"""Exact finite bounds for induced triangle-free sets in K4-free graphs."""
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations
from math import comb


@lru_cache(None)
def independent_counts(order, edges, degree_cap):
    """Lower-bound each face number of a triangle-free graph's independent sets.

    None rules out this parameter triple. The other return values can also
    describe relaxed parameter triples for which no graph exists.
    """
    if edges < 0 or edges > order * order // 4 or 2 * edges > order * degree_cap:
        return None
    if not edges:
        return tuple(comb(order, size) for size in range(order + 1))

    best = None
    least_max_degree = (2 * edges + order - 1) // order
    for degree in range(least_max_degree, min(degree_cap, order - 1, edges) + 1):
        outside = order - degree - 1
        without_center = independent_counts(order - 1, edges - degree, degree)
        if without_center is None:
            continue

        # N(v) is independent. Removing v leaves cross edges and edges
        # within the outside. Sum the degrees over outside vertices as well.
        lower = max(0, edges - degree - degree * outside)
        upper = min(edges - degree, outside * outside // 4,
                    outside * degree - (edges - degree))
        for exterior_edges in range(lower, upper + 1):
            exterior = independent_counts(outside, exterior_edges, degree)
            if exterior is None:
                continue
            counts = tuple(
                (without_center[j] if j < order else 0)
                + (exterior[j - 1] if 1 <= j <= outside + 1 else 0)
                for j in range(order + 1)
            )
            best = counts if best is None else tuple(map(min, best, counts))

    if best is not None and order >= 3:
        # Inclusion-exclusion on triples is exact in a triangle-free graph.
        # Degree smoothing minimizes the number of two-edge paths.
        mean_floor, remainder = divmod(2 * edges, order)
        paths = ((order - remainder) * comb(mean_floor, 2)
                 + remainder * comb(mean_floor + 1, 2))
        triples = comb(order, 3) - (order - 2) * edges + paths
        best = best[:3] + (max(best[3], triples),) + best[4:]
    return best


@lru_cache(None)
def priority_bounds(order):
    """Minimum lower bound on survival at each possible edge upper bound."""
    chances = []
    for edges in range(order * order // 4 + 1):
        counts = independent_counts(order, edges, max(0, order - 1))
        if counts is None:
            chances.append(Fraction(1))
        else:
            chances.append(sum(Fraction(count, comb(order, j))
                               for j, count in enumerate(counts)) / (order + 1))
    return tuple(accumulate(chances, min))


def twice_charge_cap(slack):
    # R(3,t) <= binomial(t+1,2), including t=1. A clique-free link with
    # independence <=t-1 has at most R(3,t)-1 vertices.
    return max(2 * closed + comb(slack + 3 - closed, 2) - 1
               for closed in range(slack + 2))


def verify_slice(order, target, slope=Fraction(1, 20)):
    """Prove that every K4-free graph of this order has a triangle-free (target+1)-set."""
    cap = target
    min_degree = (2 * (order - 1) + cap) // (cap + 1)
    assert min_degree >= 4
    worst = None
    checked = 0
    bands = []
    for d in range(min_degree, cap + 1):
        local = None
        for deficit in range(d * (cap - min_degree) + 1):
            neighbor_sum = d * cap - deficit
            twice_cross = (2 * (neighbor_sum - 4 * (order - d) - (d - 4))
                           + d * twice_charge_cap(target - d))
            edges = min(d * d // 4, twice_cross // 4,
                        (neighbor_sum + d - 2 * (order - 1)) // 2)
            if edges < 0:
                continue
            scaled = order * priority_bounds(d)[edges]
            residual = scaled - target - slope * (deficit - d * (cap - d))
            item = (residual, d, deficit, edges)
            worst = item if worst is None else min(worst, item)
            local = item if local is None else min(local, item)
            checked += 1
        if local is not None:
            bands.append(local)
    assert worst is not None and worst[0] > 0, worst
    print(f'n={order}, target={target+1}, rows={checked}, minimum slack={worst}')
    print('By degree, floor(1000 times the minimum slack):',
          [(d, 1000 * residual.numerator // residual.denominator)
           for residual, d, _, _ in bands])
    return worst[0]


def popcount(vertices):
    return bin(vertices).count("1")


def masks(vertices):
    while vertices:
        bit = vertices & -vertices
        yield bit.bit_length() - 1
        vertices ^= bit


def check_small_graphs():
    total = saturated = charged = 0
    for order in range(1, 7):
        pairs = tuple(combinations(range(order), 2))
        full = (1 << order) - 1
        for graph in range(1 << len(pairs)):
            adj = [0] * order
            for i, (u, v) in enumerate(pairs):
                if graph & (1 << i):
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            triangles = {((1 << u) | (1 << v) | (1 << w))
                         for u, v in pairs if (adj[u] >> v) & 1
                         for w in masks(adj[u] & adj[v]) if v < w}
            if not triangles:
                counts = [0] * (order + 1)
                for subset in range(full + 1):
                    if all(not (adj[u] & subset) for u in masks(subset)):
                        counts[popcount(subset)] += 1
                bound = independent_counts(order, popcount(graph),
                                           max(popcount(x) for x in adj))
                assert bound is not None and all(b <= c for b, c in zip(bound, counts))
                total += 1
            if any(adj[u] & adj[v] & adj[w] for triangle in triangles
                   for u, v, w in [tuple(masks(triangle))]):
                continue
            if any(not any(adj[a] & adj[u] & adj[v] for a in masks(adj[u] & adj[v]))
                   for u, v in pairs if not (adj[u] >> v) & 1):
                continue
            saturated += 1
            target = max(popcount(s) for s in range(full + 1)
                         if not any(t & s == t for t in triangles))
            for v, link in enumerate(adj):
                degree = popcount(link)
                if degree < 4:
                    continue
                # With no nonneighbors the saturation implication is vacuous.
                if not any(adj[u] & link for u in masks(link)):
                    continue
                edges = sum(popcount((adj[u] & link)) for u in masks(link)) // 2
                sigma = sum(popcount(adj[u]) for u in masks(link))
                assert 2 * edges <= sigma + degree - 2 * (order - 1)
                assert 4 * edges <= (2 * (sigma - 4 * (order - degree) - (degree - 4))
                                     + degree * twice_charge_cap(target - degree))
                charged += 1
    print('Exact small-graph replay:', total, 'triangle-free graphs,',
          saturated, 'K4-saturated graphs,', charged, 'tested nonempty link cases.')


if __name__ == '__main__':
    assert verify_slice(163, 25) == Fraction(748072, 2523675)
    verify_slice(157, 24)
    check_small_graphs()
