"""Exact independent-set coefficient bounds with local triple and quartet counts."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def balanced_pairs(slots, total):
    """Minimum sum of binomial(t,2) over nonnegative t with the given sum."""
    if slots == 0:
        assert total == 0
        return 0
    low, more = divmod(total, slots)
    return (slots - more) * choose(low, 2) + more * choose(low + 1, 2)


def twice_vertex_cost(order, degree):
    return (2 * (order - 4) * choose(degree, 2) - 2 * choose(degree, 3)
            - degree * (degree - 1)**2)


@lru_cache(None)
def minimum_cost(order, center_degree, slots, total_degree, neighbors):
    """Minimize a separable integer cost over one side of the link partition."""
    if slots == 0:
        return 0 if total_degree == 0 else None
    degree_floor = int(neighbors)
    lower = max(degree_floor, total_degree - center_degree * (slots - 1))
    upper = min(center_degree, total_degree - degree_floor * (slots - 1))
    best = None
    for degree in range(lower, upper + 1):
        residual = minimum_cost(order, center_degree, slots - 1,
                                total_degree - degree, neighbors)
        if residual is None:
            continue
        cost = twice_vertex_cost(order, degree)
        if neighbors:
            cost += (center_degree - degree)**2
        candidate = cost + residual
        best = candidate if best is None else min(best, candidate)
    return best


@lru_cache(None)
def counts(order, edges, degree_cap):
    """Lower-bound the independent j-set count of every triangle-free link."""
    if edges < 0 or edges > order * order // 4 or 2 * edges > order * degree_cap:
        return None
    if edges == 0:
        return tuple(choose(order, j) for j in range(order + 1))
    best = None
    least_maximum_degree = (2 * edges + order - 1) // order
    for degree in range(least_maximum_degree, min(degree_cap, order - 1, edges) + 1):
        outside = order - degree - 1
        without_center = counts(order - 1, edges - degree, degree)
        if without_center is None:
            continue
        lower = max(0, edges - degree - degree * outside)
        upper = min(edges - degree, outside * outside // 4,
                    outside * degree - (edges - degree))
        for exterior_edges in range(lower, upper + 1):
            exterior = counts(outside, exterior_edges, degree)
            if exterior is None:
                continue
            neighbor_sum = edges - exterior_edges
            outside_sum = edges - degree + exterior_edges
            if not (degree <= neighbor_sum <= degree**2
                    and 0 <= outside_sum <= outside * degree):
                continue
            branch = [(without_center[j] if j < order else 0)
                      + (exterior[j - 1] if 1 <= j <= outside + 1 else 0)
                      for j in range(order + 1)]
            paths = (choose(degree, 2) + balanced_pairs(degree, neighbor_sum)
                     + balanced_pairs(outside, outside_sum))
            if order >= 3:
                triples = choose(order, 3) - (order - 2) * edges + paths
                branch[3] = max(branch[3], triples)
            if order >= 4:
                twice_cost = (twice_vertex_cost(order, degree)
                              + minimum_cost(order, degree, degree, neighbor_sum, True)
                              + minimum_cost(order, degree, outside, outside_sum, False))
                twice_cycles = balanced_pairs(choose(order, 2) - edges, paths)
                twice_quartets = (2 * (choose(order, 4) - choose(order - 2, 2) * edges
                                      + choose(edges, 2)) + twice_cost + twice_cycles)
                branch[4] = max(branch[4], (twice_quartets + 1) // 2)
            best = branch if best is None else list(map(min, best, branch))
    return None if best is None else tuple(best)


@lru_cache(None)
def survival(order, edges, degree_cap):
    coeffs = counts(order, edges, degree_cap)
    if coeffs is None:
        return None
    return sum(Fraction(value, choose(order, j))
               for j, value in enumerate(coeffs)) / (order + 1)


def small_replay():
    tested = 0
    for order in range(1, 7):
        pairs = list(combinations(range(order), 2))
        for graph in range(1 << len(pairs)):
            neighbors = [0] * order
            for i, (u, v) in enumerate(pairs):
                if graph & (1 << i):
                    neighbors[u] |= 1 << v
                    neighbors[v] |= 1 << u
            if any(neighbors[u] & neighbors[v] for u, v in pairs if neighbors[u] & (1 << v)):
                continue
            edges = bin(graph).count("1")
            degrees = [bin(mask).count("1") for mask in neighbors]
            paths = sum(choose(t, 2) for t in degrees)
            exact = [0] * (order + 1)
            for subset in range(1 << order):
                if all(not (neighbors[x] & subset)
                       for x in range(order) if subset & (1 << x)):
                    exact[bin(subset).count("1")] += 1
            if order >= 4:
                cycles2 = sum(choose(bin(neighbors[u] & neighbors[v]).count("1"), 2)
                              for u, v in pairs)
                assert cycles2 % 2 == 0
                quartets = (choose(order, 4) - choose(order - 2, 2) * edges
                            + choose(edges, 2) + (order - 4) * paths
                            - sum(choose(t, 3) for t in degrees) + cycles2 // 2
                            - sum((degrees[u] - 1) * (degrees[v] - 1)
                                  for u, v in pairs if neighbors[u] & (1 << v)))
                assert quartets == exact[4]
            for cap in {max(degrees), order - 1}:
                coeffs = counts(order, edges, cap)
                assert coeffs is not None and all(b <= c for b, c in zip(coeffs, exact))
            tested += 1
    assert tested == 6228
    print(f'Quartet identity and coefficient bounds checked on {tested} triangle-free graphs.')


if __name__ == '__main__':
    small_replay()
    for d, e in [(25, 40), (26, 48)]:
        print(f'd={d}, e={e}, priority lower bound {survival(d, e, d - 1)}')
