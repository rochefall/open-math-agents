"""Two exact obstructions to a local priority certificate at 181 vertices."""
from fractions import Fraction
from functools import lru_cache
from math import comb

ORDER = 27
CYCLE = {(v, v + 1) for v in range(26)} | {(0, 26)}
HAMILTONIAN = CYCLE | {
    (2, 6), (2, 12), (2, 20), (2, 22), (2, 24), (5, 20), (5, 22), (5, 24),
    (6, 17), (8, 12), (8, 20), (8, 22), (8, 24), (8, 26), (11, 20),
    (12, 15), (12, 17), (12, 19), (15, 20), (15, 22), (15, 24), (15, 26),
    (17, 20), (17, 22), (17, 24), (17, 26), (19, 22), (19, 24), (19, 26),
    (20, 23), (21, 24),
}
FIRST = {
    (0, 2), (0, 8), (0, 9), (0, 10), (0, 11), (0, 15), (0, 18), (0, 25),
    (1, 5), (1, 11), (2, 3), (2, 6), (2, 14), (2, 16), (2, 20), (2, 21),
    (2, 23), (3, 5), (3, 11), (3, 22), (3, 24), (4, 7), (5, 6), (5, 7),
    (5, 9), (5, 10), (5, 15), (5, 18), (6, 8), (6, 11), (6, 13), (6, 22),
    (6, 26), (7, 21), (7, 25), (8, 20), (8, 21), (9, 14), (9, 21), (9, 23),
    (10, 17), (10, 22), (11, 20), (11, 21), (11, 23), (12, 13), (12, 18),
    (12, 21), (14, 22), (15, 21), (15, 23), (18, 20), (18, 22), (18, 26),
    (21, 22), (21, 26), (22, 23), (22, 25),
}


def verify(edges, expected_counts, expected_probability, half_slot_cap):
    adj = [0] * ORDER
    for a, b in edges:
        assert 0 <= a < b < ORDER
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    assert len(edges) == 58
    assert all(not adj[a] & adj[b] for a, b in edges)
    degrees = [bin(nbrs).count("1") for nbrs in adj]
    assert max(degrees) == 9
    assert sum(comb(k, 2) for k in degrees) == 279
    assert sum(min(2, k) for k in degrees) // 2 == half_slot_cap

    @lru_cache(None)
    def counts(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        u = bit.bit_length() - 1
        rest = mask ^ bit
        omit = counts(rest)
        take = counts(rest & ~adj[u])
        result = list(omit) + [0] * max(0, 1 + len(take) - len(omit))
        for size, num in enumerate(take):
            result[size + 1] += num
        return tuple(result)

    poly = counts((1 << ORDER) - 1)
    assert poly == expected_counts
    probability = sum(Fraction(num, comb(ORDER, size)) for size, num in enumerate(poly)) / (ORDER + 1)
    assert probability == expected_probability and 181 * probability < 27
    return 181 * probability


if __name__ == "__main__":
    original = verify(FIRST,
                      (1, 27, 293, 1754, 6595, 16634, 29114, 35839, 30916,
                       18273, 7035, 1585, 158),
                      Fraction(30696691, 205931880), 24)
    assert original == Fraction(5556101071, 205931880)
    assert CYCLE <= HAMILTONIAN
    stronger = verify(HAMILTONIAN,
                      (1, 27, 293, 1754, 6566, 16345, 27887, 32944, 26771,
                       14596, 5076, 1026, 102, 4),
                      Fraction(152910997, 1029659400), 27)
    assert stronger == Fraction(27676890457, 1029659400)
    print("181 times survival in the original and Hamiltonian links:", original, stronger)
