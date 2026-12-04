"""Exact forest-repair certificate for a 30-set at order 206."""
from fractions import Fraction
from functools import lru_cache
from math import lcm
from verify_forest_repair import pure_book_weight
from verify_mixed_pair_pressure import basic_scalar, scalar, zero_slack

from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights,
                                      ramsey_table)


@lru_cache(None)
def book_floor(order, book):
    """Uniform per additional page; keep a 10^-9 rational lower bound."""
    residual = max(0, order-book-1)
    profiles = [counts(residual, e, book) for e in range(residual**2//4+1)]
    lower = list(map(min, zip(*(row for row in profiles if row is not None))))
    value = 2*sum(ways*pure_book_weight(order, size+1, book)/(size+1)
                  for size, ways in enumerate(lower))
    return Fraction(value.numerator*10**9//value.denominator, 10**9)


def verify(n, m, book, slope, diamond, lo=0, hi=None):
    """Assume a saturated host with triangle-free number <= m and degree <= D."""
    D = m
    hi = m if hi is None else hi
    minimum = (2 * (n - 1) + D) // (D + 1)
    ramsey = ramsey_table(m + 2, False)
    assert slope >= 0 and diamond >= 0 and minimum >= 4
    worst = None
    checked = refined = 0
    for d in range(min(hi,D), max(lo,minimum)-1, -1):
        shifted = diamond + n*book_floor(d,book)
        scale = lcm(slope.denominator, diamond.denominator, shifted.denominator)
        A, B, C = (int(scale*value) for value in (slope, diamond, shifted))
        den, weights = priority_weights(d)
        k = m - d
        outside = n - d - 1
        charge = max(2*c + ramsey[k+2-c] - 1 for c in range(k+2))
        budget = 2*(d*D - 4*(n-d) - (d-4)) + d*charge
        max_h = min(d*d//4, d*book//2, (d*D+d-2*(n-1))//2, budget//4)
        for h in range(max_h, -1, -1):
            xmax = min(d*(D-minimum), d*D+d-2*(n-1)-2*h, (budget-4*h)//2)
            base = counts(d, h, book)
            if base is None:
                continue
            U0 = min(outside, (k+1)*h, d*(ramsey[k+2]-1)//2)
            charges = []
            for x in range(xmax+1) if k == 0 else [xmax]:
                U = U0
                if k == 0:
                    K = d*D - x - 2*h - 4*outside
                    if K < 0:
                        continue
                    U = min(U, (d+4*K)//2)
                J = 2*outside-U
                if k == 0:
                    J = max(J, basic_scalar(m, outside, h, K), scalar(m, outside, h, K))
                    if K == 0:
                        J = max(J, zero_slack(m, outside, h))
                charges.append((A*(x-d*(D-d))-C*J, x, J))
            if not charges:
                continue
            extra, x, J = max(charges)
            raw = sum(w*c for w,c in zip(weights,base))
            for M in range(balanced_pairs(d,2*h), maximum_pairs(d,2*h,book)+1):
                target = scale*m + extra + B*M
                triples = choose(d,3) - (d-2)*h + M
                score = raw + weights[3]*max(0,triples-base[3])
                if n*score*scale <= target*den:
                    refined += 1
                    improved = conditioned_weight(d,d,h,book,M)
                    if improved is None:
                        continue
                    score = max(score,improved)
                delta = n*score*scale - target*den
                row = (Fraction(delta,scale*den),d,h,M,x,J)

                if worst is None or row < worst:
                    worst = row
                checked += 1
        print("degree", d, "minimum", worst, flush=True)
        conditioned_weight.cache_clear()
        deletion_choices.cache_clear()
    assert worst is not None
    print(f'n={n} m={m} D={D} book={book} checked={checked} refined={refined} minimum={worst}',flush=True)
    return worst



if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1:
        n, m, book = map(int, sys.argv[1:4])
        row = verify(n, m, book, Fraction(sys.argv[4]), Fraction(sys.argv[5]),
                     *(int(v) for v in sys.argv[6:]))
        assert row[0] > 0, row
    else:
        row = verify(206, 29, 17, Fraction(4,25), Fraction(9,500))
        assert row == (Fraction(64892562583,2574148500000000),22,44,385,162,183), row
