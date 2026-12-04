"""Exact zero-discharge test for the 181-vertex local bound with U <= 15."""
from fractions import Fraction
from functools import lru_cache
from math import comb

EDGES = {
    (0, 10), (0, 15), (1, 11), (1, 26), (2, 4), (2, 7), (2, 10),
    (2, 22), (2, 24), (2, 26), (3, 11), (3, 12), (3, 22), (3, 24),
    (3, 26), (4, 15), (5, 9), (5, 22), (6, 14), (6, 21), (7, 8),
    (7, 16), (8, 10), (8, 12), (8, 18), (8, 20), (8, 22), (8, 24),
    (8, 26), (9, 20), (9, 24), (9, 26), (10, 14), (12, 21), (13, 20),
    (13, 22), (13, 24), (13, 26), (14, 22), (14, 24), (14, 26), (15, 22),
    (15, 24), (15, 26), (16, 23), (16, 24), (16, 26), (17, 18), (17, 23),
    (17, 24), (17, 26), (19, 22), (19, 24), (19, 25), (21, 22), (21, 24),
    (21, 26), (25, 26),
}

CYCLE = (0, 10, 2, 4, 15)
CLEAN = ((3, 11), (6, 14), (7, 8), (9, 20), (12, 21), (13, 22), (16, 23), (17, 18), (19, 24), (25, 26))
REMOTE, ANCHOR = 1, 5


def verify():
    n = 27
    adj = [0] * n
    for u, v in EDGES:
        assert 0 <= u < v < n
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    assert len(EDGES) == 58
    assert all(adj[u] & adj[v] == 0 for u, v in EDGES)
    degrees = [bin(a).count("1") for a in adj]
    assert min(degrees) == 2 and max(degrees) == 12
    assert sum(comb(d, 2) for d in degrees) == 291

    # The extremal component pattern for 15 unique blockers fits the link.
    # These checks concern its old vertices alone.
    vertices = list(CYCLE) + [v for edge in CLEAN for v in edge] + [REMOTE, ANCHOR]
    assert sorted(vertices) == list(range(n))
    cycle_edges = list(zip(CYCLE, CYCLE[1:] + CYCLE[:1]))
    assert all(adj[u] >> v & 1 for u, v in cycle_edges + list(CLEAN))
    assert all(not (adj[REMOTE] >> v & 1) for v in CYCLE)
    assert degrees[ANCHOR] >= 2

    @lru_cache(None)
    def counts(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        u = bit.bit_length() - 1
        rest = mask ^ bit
        omit = counts(rest)
        take = counts(rest & ~adj[u])
        result = list(omit) + [0] * max(0, len(take) + 1 - len(omit))
        for k, count in enumerate(take):
            result[k + 1] += count
        return tuple(result)

    poly = counts((1 << n) - 1)
    assert poly == (1, 27, 293, 1766, 6687, 16813, 28675, 33121, 25336,
                    12249, 3452, 500, 32)
    assert len(poly) - 1 == 12
    p = sum(Fraction(count, comb(n, k)) for k, count in enumerate(poly)) / (n + 1)
    assert p == Fraction(748716649, 5019589575)
    assert 181*p == Fraction(135517713469, 5019589575)
    assert 27 - 181*p == Fraction(11205056, 5019589575)

    # Every independent P passes the maximum-neighborhood coverage cut.
    # Its complement C has e(C) = 58 - sum of degrees on P.
    def check_covers(candidates, size, degree_sum):
        assert 28 * (27-size) >= 2*153 + 58 + (58-degree_sum)
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            u = bit.bit_length() - 1
            check_covers(candidates & ~adj[u], size+1, degree_sum+degrees[u])

    check_covers((1 << n) - 1, 0, 0)
    assert 2*(181 - n - 1) - 15 == 291
    print(f"181p = {181*p} = {float(181*p):.12f}")
    print(f"27 - 181p = {27-181*p} > 0")


if __name__ == "__main__":
    verify()
