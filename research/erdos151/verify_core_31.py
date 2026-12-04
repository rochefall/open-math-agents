"""Certify the nonsplitting order-31 threshold. Python standard library only."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb


def ramsey_upper(t):
    return t * (t + 1) // 2


def small_free_size(n):
    return sum(n >= t for t in (1, 3, 6))


@cache
def margin(n, m, D, e, b):
    lo, hi = divmod(2 * e, D) if D else (0, 0)
    counts = [1]
    if D >= 1:
        counts.append(D)
    if D >= 2:
        counts.append(comb(D, 2) - e)
    if D >= 3:
        wedges = (D - hi) * comb(lo, 2) + hi * comb(lo + 1, 2)
        counts.append(max(0, comb(D, 3) - (D - 2) * e + wedges))
    result = Fraction()
    for j, count in enumerate(counts):
        weight = Fraction(1, (D + 1) * comb(D, j))
        if b:
            weight *= Fraction(sum(comb(D + 1, i) for i in range(j + 1, D + 2)), 2 ** (D + 1))
        result += weight * count
    return n * result - m


@cache
def guaranteed(n, m, f):
    """At most f protected edges, target m+1. Earlier f checked inductively."""
    if n <= m:
        return False
    if f > n // 2:
        return guaranteed(n, m, n // 2)
    if f and not guaranteed(n, m, f - 1):
        return False
    local = [[], []]
    for d in range(min(n - 1, m) + 1):
        k = m - d
        T = [max(2 * x + 4 * g + ramsey_upper(k + 2 - x - g) - 1
                 for x in range(k + 2 - g)) for g in (0, 1)]
        for b in range(min(f, d, 1) + 1):
            D = d - b
            z = min(n - d - 1, b * (m - 1), b * (ramsey_upper(k + 1) - 1))
            for J in range(min(D, f - b) + 1):
                contacts2 = d * (m + 1) - 2 * (n - 1) + J + z
                charges = D * T[0] + J * max(0, T[1] - T[0])
                contacts4 = 2 * (d * m - 4 * (n - d) - (d - 4) + J + 3 * z) + charges
                cap = min(D * D // 4, contacts2 // 2, contacts4 // 4)
                if cap >= 0:
                    lower = min(margin(n, m, D, e, b) for e in range(cap + 1))
                    local[b].append((lower, J - b * (d - 1)))
    multiplicities = (n - 2 * f, 2 * f)
    if any(N and not rows for N, rows in zip(multiplicities, local)):
        return True
    for slope in [Fraction(0), Fraction(1, 10), Fraction(1, 5),
                  Fraction(1, 3), Fraction(2, 5), Fraction(1, 2)]:
        total = sum(N * min(p + slope * j for p, j in rows)
                    for N, rows in zip(multiplicities, local) if N)
        if total > 0:
            return True
    return False


def degree_profiles(count, budget, low=0):
    if not count:
        yield ()
        return
    for d in range(low, min(9, budget // count) + 1):
        for suffix in degree_profiles(count - 1, budget - d, d):
            yield (d,) + suffix


def residual(c, f, costs):
    costs = sorted(costs)
    for j, t in enumerate((0, 1, 3, 6)):
        if t <= len(costs) and guaranteed(c - sum(costs[t-j:t]), 9 - j, f):
            return True
    return False


def check():
    for c in range(21, 30):
        h = 31 - c
        stats = Counter()
        for q in degree_profiles(h, c - 2):
            f = (c - 2 - sum(q)) // 2
            if residual(c, f, q):
                stats['direct'] += 1
                continue
            stats['refined'] += 1
            for support in product(*[(0,) + tuple(range(2, d + 1)) for d in q]):
                if any(q[i] == q[i+1] and support[i] > support[i+1] for i in range(h-1)):
                    continue
                costs = [d - small_free_size(s) for d, s in zip(q, support)]
                if residual(c, f, costs):
                    stats['restored profiles'] += 1
                    continue
                sizes = sorted(d - s + small_free_size(s) for d, s in zip(q, support))
                assert sum(sizes[-2:]) + small_free_size(h - 2) >= 10, (c, q, support)
                stats['two fibers'] += 1
        print(c, stats['direct'], stats['refined'], stats['restored profiles'], stats['two fibers'])


if __name__ == "__main__":
    check()
