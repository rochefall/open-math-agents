"""Exact order-40 core certificate. Uses only the Python standard library."""
from fractions import Fraction
from math import comb


def charge_bound(k):
    ramsey = {1: 1, 2: 3, 3: 6}
    return max(
        2 * c + 4 * g + ramsey[k + 2 - c - g] - 1
        for c in range(k + 2)
        for g in range(2)
        if c + g <= k + 1
    )


def priority_lower_bound(degree, cap, matched):
    assert 2 * cap > degree
    independent = [
        1, degree, comb(degree, 2) - cap,
        comb(degree, 3) - (degree - 2) * cap + 1,
    ]
    score = Fraction()
    for j, count in enumerate(independent):
        assert count >= 0
        weight = Fraction(1, (degree + 1) * comb(degree, j))
        if matched:
            tail = sum(comb(degree + 1, i) for i in range(j + 1, degree + 2))
            weight *= Fraction(tail, 2 ** (degree + 1))
        score += count * weight
    return score


def prove_rows():
    assert (charge_bound(0), charge_bound(1)) == (4, 6)
    expected = {
        (8, 0): (6, Fraction(43, 28)),
        (9, 0): (9, Fraction(1, 28)),
        (9, 1): (8, Fraction(497, 3072)),
    }
    rows = [(d, b) for d in range(10) for b in range(2) if d - b >= 8]
    assert set(rows) == set(expected)
    for d, b in rows:
        D = d - b
        four_e = 2 * (9 * d - 4 * (30 - d) - (d - 4) + D) + D * charge_bound(9 - d)
        cap = four_e // 4
        margin = 30 * priority_lower_bound(D, cap, bool(b)) - 9
        assert (cap, margin) == expected[d, b] and margin > 0
        print(f"d={d} b={b} link_edges<={cap} 30P-9>={margin}")


if __name__ == "__main__":
    prove_rows()
