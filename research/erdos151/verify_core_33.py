"""The order-33 exterior certificate for Erdős 151. Standard library only."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb


def ramsey_bound(t):
    return t * (t + 1) // 2


def margin(n, m, degree, edges, matched):
    counts = [1]
    if degree >= 1:
        counts.append(degree)
    if degree >= 2:
        counts.append(comb(degree, 2) - edges)
    if degree >= 3:
        repeated = int(2 * edges > degree)
        counts.append(max(0, comb(degree, 3) - (degree - 2) * edges + repeated))
    score = Fraction()
    for j, count in enumerate(counts):
        weight = Fraction(1, (degree + 1) * comb(degree, j))
        if matched:
            tail = sum(comb(degree + 1, i) for i in range(j + 1, degree + 2))
            weight *= Fraction(tail, 2 ** (degree + 1))
        score += count * weight
    return n * score - m


@cache
def admits_large_set(n, m, f):
    """Prove an admissible (m+1)-set, assuming at most f protected matching edges."""
    for d in range(min(m, n - 1) + 1):
        k = m - d
        charge = [
            max(2 * c + 4 * g + ramsey_bound(k + 2 - c - g) - 1
                for c in range(k + 2 - g))
            for g in (0, 1)
        ]
        for b in range(min(1, d, f) + 1):
            D = d - b
            B = min(D, f - b)
            Z = min(n - d - 1, b * (m - 1), b * (ramsey_bound(k + 1) - 1))
            charge_sum = D * charge[0] + B * max(0, charge[1] - charge[0])
            twice_cap = d * (m + 1) - 2 * (n - 1) + B + Z
            fourth_cap = 2 * (d * m - 4 * (n - d) - (d - 4) + B + 3 * Z) + charge_sum
            cap = min(D * D // 4, twice_cap // 2, fourth_cap // 4)
            for e in range(cap + 1):
                if margin(n, m, D, e, b) <= 0:
                    return False
    return True


def degree_profiles(count, budget, floor=0):
    if count == 0:
        yield ()
        return
    for q in range(floor, min(9, budget // count) + 1):
        for suffix in degree_profiles(count - 1, budget - q, q):
            yield (q,) + suffix


def check():
    expected = {
        23: (0, 2332, 1312), 24: (0, 3550, 376), 25: (0, 3783, 122),
        26: (0, 3461, 8), 27: (454, 2162, 0), 28: (169, 1395, 0),
        29: (434, 254, 0),
    }
    for c, results in expected.items():
        histogram = Counter()
        for q in degree_profiles(33 - c, c):
            f = (c - sum(q)) // 2
            costs = [0, q[0], q[1] + q[2]]
            valid = [j for j, cost in enumerate(costs)
                     if admits_large_set(c - cost, 9 - j, f)]
            assert valid, (c, q)
            histogram[min(valid)] += 1
        totals = tuple(histogram[j] for j in range(3))
        assert totals == results
        print(f"core={c} exterior choices (0,1,2)={totals}")


if __name__ == "__main__":
    check()
