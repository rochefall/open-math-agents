"""Exact certificates for induced triangle-free sets and bare-edge covers."""
from fractions import Fraction
from itertools import accumulate
from math import comb

from verify_link_discharging import priority_bounds, twice_charge_cap
from verify_link_quartets import counts, survival
from verify_conditioned_links import verify_order


def diamond_adjusted_bounds(n, m, degree):
    """Lower envelopes after accounting globally for the exact independent triples."""
    weight = Fraction(n, (m + 1) * comb(m, 3))
    others = n - degree - 1
    slack = m - degree
    endpoint_cap = degree * (comb(slack + 3, 2) - 1) // 2
    values = []
    for edges in range(degree**2 // 4 + 1):
        coefficients = counts(degree, edges, degree - 1)
        if coefficients is None:
            values.append(None)
            continue
        baseline = coefficients[3] - comb(degree, 3) + (degree - 2) * edges
        single = min(others, (slack + 1) * edges, endpoint_cap)
        correction = 2 * others - single - baseline
        values.append(n * survival(degree, edges, degree - 1) + weight * correction)
    def minimum(a, b):
        if a is None:
            return b
        return a if b is None else min(a, b)
    return tuple(accumulate(values, minimum))


def certificate(n, m, diamonds):
    """Find a rational degree-discharge multiplier and check every admissible row."""
    dmin = (2 * (n - 1) + m) // (m + 1)
    assert dmin >= 4
    rows = []
    for d in range(dmin, m + 1):
        bound = (diamond_adjusted_bounds(n, m, d) if diamonds
                 else [n * entry for entry in priority_bounds(d)])
        for deficit in range(d * (m - dmin) + 1):
            neighbor_sum = d * m - deficit
            numerator = 2 * (neighbor_sum - 4 * (n - d) - (d - 4)) + d * twice_charge_cap(m - d)
            edges = min(d**2 // 4, numerator // 4, (neighbor_sum + d - 2 * (n - 1)) // 2)
            if edges >= 0:
                rows.append((deficit - d * (m - d), bound[edges] - m))
    assert rows
    lower = max([Fraction(0)] + [margin / step for step, margin in rows if step < 0])
    upper = min([lower + 2] + [margin / step for step, margin in rows if step > 0])
    assert lower < upper
    # Search for a short certificate; strict rational inequalities are replayed below.
    for denominator in range(1, 1001):
        slope = Fraction(int(lower * denominator) + 1, denominator)
        if slope < upper:
            break
    else:
        slope = (lower + upper) / 2
    margin = min(value - slope * step for step, value in rows)
    assert margin > 0, (n, m, margin)
    return slope, margin, len(rows)


# For each m the indicated order guarantees an induced triangle-free (m+1)-set.
# The property persists at larger orders by restriction to an induced subgraph.
THRESHOLDS = dict(zip(range(7, 27),
    [18,22,27,32,38,44,50,57,65,73,81,90,99,108,118,127,140,150,160,170]))

# Each entry is an order of a published triangle-free graph with independence
# number at most m. See Erdos151-diamond-ranges.txt for attribution.
WITNESS = dict(zip(range(7, 28),
    [27,35,38,45,48,57,63,72,78,91,97,105,110,121,130,136,150,159,162,171,180]))


def verify():
    # Each selected endpoint consumes its own closed neighborhood including all pages.
    # Greedy choices in the remainder are completed by the elementary R(4,t) bound.
    # Fields are book cap, number of greedy choices, last independent size, and rates.
    conditioned = {
        22: (15, 4, 5, Fraction(1, 12), Fraction(1, 80)),
        25: (15, 4, 6, Fraction(1, 10), Fraction(2, 125)),
        26: (16, 5, 5, Fraction(1, 10), Fraction(2, 125)),
    }
    for m, n in THRESHOLDS.items():
        if m in conditioned:
            book, greedy, last, slope, path_rate = conditioned[m]
            assert n - greedy * (m + 1) >= comb(last + 2, 3)
            assert m - greedy - last <= book
            verify_order(n, m, book, slope, path_rate, elementary=False)
            continue
        slope, margin, row_count = certificate(n, m, diamonds=(m >= 24))
        print(f'm={m}, n={n}, slope={slope}, positive margin={margin}, rows={row_count}', flush=True)
    for n in range(1, 181):
        # Potential counterexamples with beta <=6 are excluded by vertex-link coloring.
        for m in range(7, 27):
            if n <= WITNESS[m]:
                continue
            approved_cover = 10 if n <= 162 else n - (160 if n <= 171 else 170)
            assert n - approved_cover >= THRESHOLDS[m], (n, m)
        assert n <= WITNESS[27]


if __name__ == '__main__':
    verify()
