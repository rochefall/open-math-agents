"""Exact finite discharging with the alternating-page bound at maximum links."""
from fractions import Fraction
from math import lcm

from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights,
                                      ramsey_table)


def verify(n, m, book, slope, diamond, degree_cap=None):
    """Assume a saturated host with triangle-free number <= m and degree <= D."""
    D = m if degree_cap is None else degree_cap
    minimum = (2 * (n - 1) + D) // (D + 1)
    ramsey = ramsey_table(m + 2, False)
    scale = lcm(slope.denominator, diamond.denominator)
    A, B = int(scale * slope), int(scale * diamond)
    assert A >= 0 and B >= 0 and minimum >= 4
    worst = None
    checked = refined = 0
    for d in range(D, minimum - 1, -1):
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
                charges.append((A*(x-d*(D-d))-B*J, x, J))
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
                assert delta > 0, (n,m,D,book,row)
                if worst is None or row < worst:
                    worst = row
                checked += 1
        conditioned_weight.cache_clear()
        deletion_choices.cache_clear()
    assert worst is not None
    print(f'n={n} m={m} D={D} book={book} checked={checked} refined={refined} minimum={worst}',flush=True)
    return worst


# Use the strongest replayed row needed at each order. Each row gives
# the saturated degree cap and the recorded minimum rational margin.
INSTANCES = [
    (97, 19, 12, '17/100', '3/100', 19, '1/31920'),
    (107, 20, 13, '17/100', '3/100', 20, '41/19950'),
    (117, 21, 14, '17/100', '3/100', 21, '39/64600'),
    (124, 22, 14, '17/100', '3/100', 22, '26/169575'),
    (137, 23, 14, '17/100', '3/100', 23, '191/1162800'),
    (146, 24, 15, '9/50', '1/40', 24, '1/17100'),
    (158, 25, 15, '19/100', '29/1000', 25, '7/726750'),
    (181, 27, 17, '1/6', '11/500', 26, '5717/111919500'),
    (182, 27, 17, '4/25', '21/1000', 27, '1537/10659000'),
    (195, 28, 17, '3/20', '19/1000', 28, '4/221375'),
    (209, 29, 18, '4/25', '9/500', 29, '13/241500'),
]


if __name__ == '__main__':
    import sys
    if len(sys.argv)>1:
        n,m,book = map(int,sys.argv[1:4])
        verify(n,m,book,Fraction(sys.argv[4]),Fraction(sys.argv[5]),
               int(sys.argv[6]) if len(sys.argv)>6 else None)
    else:
        for n,m,book,slope,diamond,D,expected in INSTANCES:
            row = verify(n,m,book,Fraction(slope),Fraction(diamond),D)
            assert row[0] == Fraction(expected), (n,row)
