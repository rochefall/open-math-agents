"""Exact discharging with counts of opposite contacts at maximum links."""
from fractions import Fraction
from math import lcm

from verify_mixed_pair_pressure import basic_scalar, scalar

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
                if k == 0:
                    J = max(J, basic_scalar(m, outside, h, K), scalar(m, outside, h, K))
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


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('orders', nargs='*', type=int)
    args = parser.parse_args()
    cases = {180:(27,17,'4/25','1/50'), 181:(27,17,'4/25','1/50'),
             193:(28,17,'4/25','1/50'), 194:(28,17,'4/25','1/50')}
    for order in args.orders or (180,193):
        m, book, slope, diamond = cases[order]
        verify(order, m, book, Fraction(slope), Fraction(diamond))
