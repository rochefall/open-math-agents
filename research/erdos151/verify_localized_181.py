"""At order 181 a saturated counterexample must have contact slack at most five."""
from fractions import Fraction
from pathlib import Path
import sys

# The publication bundle puts the conditioned recurrence in this directory.
if not (Path(__file__).with_name('verify_conditioned_links.py')).exists():
    sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'outputs'))
from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights, ramsey_table)


def verify():
    n = 181
    maximum = 27
    book = 17
    slope = Fraction(4, 25)
    path_rate = Fraction(1, 50)
    least_degree = (2 * (n - 1) + maximum) // (maximum + 1)
    ramsey = ramsey_table(maximum + 2, False)
    total = 0
    minimum = None
    for degree in range(maximum, least_degree - 1, -1):
        gap = maximum - degree
        outside = n - degree - 1
        denominator, weights = priority_weights(degree)
        twice_star = max(2 * c + ramsey[gap + 2 - c] - 1 for c in range(gap + 2))
        cut_limit = 2 * (degree * maximum - 4 * (n - degree) - (degree - 4)) + degree * twice_star
        edge_limit = min(degree * degree // 4, degree * book // 2, cut_limit // 4,
                         (degree * maximum + degree - 2 * (n - 1)) // 2)
        for edges in range(edge_limit + 1):
            deficit_limit = min(degree * (maximum - least_degree), (cut_limit - 4 * edges) // 2,
                                degree * maximum + degree - 2 * (n - 1) - 2 * edges)
            # Negation of the claimed structural conclusion.
            if degree == maximum:
                deficit_limit = min(deficit_limit, 111 - 2 * edges)
            if deficit_limit < 0:
                continue
            ordinary = counts(degree, edges, book)
            if ordinary is None:
                continue
            raw = sum(a * b for a, b in zip(ordinary, weights))
            unique = min(outside, (gap + 1) * edges, degree * (ramsey[gap + 2] - 1) // 2)
            max_deficit = {}
            deficits = range(deficit_limit + 1) if degree == maximum else (deficit_limit,)
            for deficit in deficits:
                cap = unique
                if degree == maximum:
                    budget = degree * maximum - deficit - 2 * edges - 4 * outside
                    cap = min(cap, (degree + 4 * budget) // 2)
                common = 2 * outside - cap
                max_deficit[common] = deficit
            targets = [maximum + slope * (deficit - degree * (maximum - degree)) - path_rate * common
                       for common, deficit in max_deficit.items()]
            largest_target = max(targets)
            for paths in range(balanced_pairs(degree, 2 * edges), maximum_pairs(degree, 2 * edges, book) + 1):
                target = largest_target + path_rate * paths
                triples = choose(degree, 3) - (degree - 2) * edges + paths
                bound = raw + weights[3] * max(0, triples - ordinary[3])
                if n * bound * target.denominator <= target.numerator * denominator:
                    refined = conditioned_weight(degree, degree, edges, book, paths)
                    if refined is None:
                        continue
                    bound = max(bound, refined)
                margin = Fraction(n * bound, denominator) - target
                assert margin > 0, (degree, edges, paths, margin)
                row = (margin, degree, edges, paths)
                minimum = row if minimum is None else min(minimum, row)
                total += 1
        conditioned_weight.cache_clear()
        deletion_choices.cache_clear()
    print('181-vertex structural test:', total, 'rows, minimum', minimum)
    return total, minimum


if __name__ == '__main__':
    verify()
