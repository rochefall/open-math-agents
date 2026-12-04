"""Exact priority bounds with a prescribed number of two-edge paths in a link."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd

from verify_link_quartets import balanced_pairs, choose, counts


@lru_cache(None)
def priority_weights(root_order):
    """Integer weights for independent sets, with a shared denominator."""
    denominator = 1
    for j in range(root_order + 1):
        factor = (root_order + 1) * choose(root_order, j)
        denominator = denominator * factor // gcd(denominator, factor)
    return denominator, tuple(denominator // ((root_order + 1) * choose(root_order, j))
                              for j in range(root_order + 1))


def maximum_pairs(slots, total, maximum, minimum=0):
    """Maximum sum of binomial(t,2) with integer slots and fixed degree sum."""
    if slots == 0:
        assert total == 0
        return 0
    if maximum == minimum:
        assert total == slots * minimum
        return slots * choose(maximum, 2)
    filled, remainder = divmod(total - slots * minimum, maximum - minimum)
    cost = filled * choose(maximum, 2) + (slots - filled) * choose(minimum, 2)
    if remainder:
        cost += choose(minimum + remainder, 2) - choose(minimum, 2)
    return cost


@lru_cache(None)
def deletion_choices(root_order, order, edges, degree_cap):
    """Collect the feasible degree and exterior-edge branches before conditioning."""
    _, weights = priority_weights(root_order)
    result = []
    minimum = (2 * edges + order - 1) // order
    for degree in range(minimum, min(degree_cap, order - 1, edges) + 1):
        outside = order - degree - 1
        without_center = counts(order - 1, edges - degree, degree)
        if without_center is None:
            continue
        low = max(0, edges - degree - degree * outside)
        high = min(edges - degree, outside * outside // 4, outside * degree - (edges - degree))
        for exterior_edges in range(low, high + 1):
            exterior = counts(outside, exterior_edges, degree)
            if exterior is None:
                continue
            left_sum = edges - exterior_edges
            right_sum = edges - degree + exterior_edges
            if not (degree <= left_sum <= degree**2 and 0 <= right_sum <= outside * degree):
                continue
            central_pairs = choose(degree, 2)
            least_paths = (central_pairs + balanced_pairs(degree, left_sum)
                           + balanced_pairs(outside, right_sum))
            most_paths = (central_pairs + maximum_pairs(degree, left_sum, degree, 1)
                          + maximum_pairs(outside, right_sum, degree))
            removed_paths = central_pairs + left_sum - degree
            exterior_weight = sum(weights[j + 1] * x for j, x in enumerate(exterior))
            other_sizes = sum(weights[j] * x for j, x in enumerate(without_center)
                              if j not in (3, 4))
            other_sizes += sum(weights[j + 1] * x for j, x in enumerate(exterior)
                               if j + 1 not in (3, 4))
            ordinary_quartets = (without_center[4] if len(without_center) > 4 else 0)
            ordinary_quartets += exterior[3] if len(exterior) > 3 else 0
            whole = counts(order, edges, degree)
            if whole is not None and len(whole) > 4:
                ordinary_quartets = max(ordinary_quartets, whole[4])
            result.append((degree, least_paths, most_paths, removed_paths,
                           exterior_weight, other_sizes, ordinary_quartets))
    return result


@lru_cache(None)
def conditioned_weight(root_order, order, edges, degree_cap, paths):
    """Integer lower bound on the root-weighted independence polynomial.

    The root weights stay fixed as vertices are deleted. None means the
    parameters have been excluded, not that a numerical bound was omitted.
    """
    _, weights = priority_weights(root_order)
    if edges < 0 or edges > order * order // 4 or 2 * edges > order * degree_cap:
        return None
    if edges == 0:
        return (sum(choose(order, i) * weights[i] for i in range(order + 1))
                if paths == 0 else None)
    if not (balanced_pairs(order, 2 * edges) <= paths
            <= maximum_pairs(order, 2 * edges, degree_cap)):
        return None
    best = None
    for (degree, low, high, removed, exterior_weight,
         other_sizes, quartet_bound) in deletion_choices(root_order, order, edges, degree_cap):
        if not low <= paths <= high:
            continue
        child = conditioned_weight(root_order, order - 1, edges - degree, degree,
                                   paths - removed)
        if child is None:
            continue
        if order >= 3:
            triples = choose(order, 3) - (order - 2) * edges + paths
            other_sizes += weights[3] * triples
        if order >= 4:
            const = choose(order, 4) - choose(order - 2, 2) * edges + choose(edges, 2)
            twice_cycles = balanced_pairs(choose(order, 2) - edges, paths)
            # g(t)/binom(t,2) = 2(3d-7-4t)/3 for t>=2, minimized at max degree.
            six_quartets = (6 * const + 2 * (3 * order - 7 - 4 * degree) * paths
                            + 3 * twice_cycles)
            quartet_bound = max(quartet_bound, (six_quartets + 5) // 6)
            other_sizes += weights[4] * quartet_bound
        candidate = max(child + exterior_weight, other_sizes)
        best = candidate if best is None else min(best, candidate)
    return best


# Upper bounds through R(3,9), then the Ramsey recursion.
def ramsey_table(size, elementary):
    if elementary:
        return [choose(t + 1, 2) for t in range(size + 1)]
    table = [0, 1, 3, 6, 9, 14, 18, 23, 28, 36]
    for t in range(len(table), size + 1):
        table.append(table[-1] + t)
    return table


def verify_order(n, m, book, slope, path_rate, elementary=True):
    """Check the two discharging terms together, with exact rational arithmetic."""
    ramsey = ramsey_table(m + 2, elementary)
    minimum_degree = (2 * (n - 1) + m) // (m + 1)
    assert minimum_degree >= 4
    worst = None
    checked = refined = 0
    for d in range(m, minimum_degree - 1, -1):
        denominator, weights = priority_weights(d)
        slack = m - d
        charge = max(2 * c + ramsey[slack + 2 - c] - 1 for c in range(slack + 2))
        max_edges = min(d * d // 4, d * book // 2, (d * m + d - 2 * (n - 1)) // 2,
                        (2 * (d * m - 4 * (n - d) - (d - 4)) + d * charge) // 4)
        for e in range(max_edges, -1, -1):
            max_deficit = min(d * (m - minimum_degree), d * m + d - 2 * (n - 1) - 2 * e,
                              (2 * (d * m - 4 * (n - d) - (d - 4)) + d * charge - 4 * e) // 2)
            assert max_deficit >= 0
            ordinary = counts(d, e, book)
            if ordinary is None:
                continue
            max_unique = min(n - d - 1, (slack + 1) * e, d * (ramsey[slack + 2] - 1) // 2)
            common_edge_count = 2 * (n - d - 1) - max_unique
            target = m + slope * (max_deficit - d * (m - d))
            baseline = sum(w * a for w, a in zip(weights, ordinary))
            for paths in range(balanced_pairs(d, 2 * e), maximum_pairs(d, 2 * e, book) + 1):
                need = target + path_rate * (paths - common_edge_count)
                triples = choose(d, 3) - (d - 2) * e + paths
                bound = baseline + weights[3] * max(0, triples - ordinary[3])
                if n * bound * need.denominator <= need.numerator * denominator:
                    refined += 1
                    calculated = conditioned_weight(d, d, e, book, paths)
                    if calculated is None:
                        continue
                    bound = max(bound, calculated)
                margin = Fraction(n * bound, denominator) - need
                row = (margin, d, e, max_deficit, paths, common_edge_count)
                if margin <= 0:
                    raise AssertionError(row)
                worst = row if worst is None else min(worst, row)
                checked += 1
        conditioned_weight.cache_clear()
        deletion_choices.cache_clear()
    print(f'n={n}, m={m}, book={book}, checked={checked}, refined={refined}, minimum={worst}')
    return worst


def check_small():
    tested = 0
    for d in range(1, 7):
        pairs = list(combinations(range(d), 2))
        _, weights = priority_weights(d)
        for graph in range(1 << len(pairs)):
            adj = [0] * d
            for i, (x, y) in enumerate(pairs):
                if graph & (1 << i):
                    adj[x] |= 1 << y
                    adj[y] |= 1 << x
            if any(adj[x] & adj[y] for x, y in pairs if adj[x] & (1 << y)):
                continue
            degrees = [bin(mask).count("1") for mask in adj]
            paths = sum(choose(t, 2) for t in degrees)
            exact = sum(weights[bin(subset).count("1")] for subset in range(1 << d)
                        if all(not (adj[x] & subset) for x in range(d) if subset & (1 << x)))
            for cap in {max(degrees), d - 1}:
                bound = conditioned_weight(d, d, bin(graph).count("1"), cap, paths)
                assert bound is not None and 0 <= bound <= exact
            tested += 1
    assert tested == 6228
    print(f'Conditioned weights checked against all {tested} labeled triangle-free graphs.')


if __name__ == '__main__':
    check_small()
    instances = [
        (170, Fraction(1, 10), Fraction(2, 125), Fraction(3721, 50473500)),
        (171, Fraction(2, 25), Fraction(1, 100), Fraction(19, 354200)),
        (172, Fraction(2, 25), Fraction(1, 100), Fraction(911, 10094700)),
    ]
    for n, slope, path_rate, expected in instances:
        # Five independent choices including a book endpoint leave >=R(4,5)
        # vertices, forcing five more disjoint from all pages of that edge.
        assert n - 5 * 27 >= choose(7, 3)
        row = verify_order(n, 26, 16, slope, path_rate, elementary=False)
        assert row[0] == expected
