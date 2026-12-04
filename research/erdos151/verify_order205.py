"""Full 205-vertex proof. Put all replay modules and the JSON file together."""
from fractions import Fraction
from math import lcm
from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights,
                                      ramsey_table)
from verify_forest_frontier import book_floor
from verify_rooted_index import lower_J
from verify_weighted_stars import verify as verify_advanced

def verify_ordinary(certified, lo=14, hi=29):
    n,m,book,slope,diamond = 205,29,17,Fraction(3,25),Fraction(9,500)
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
        charge = min(2*(k+1),max(2*c + ramsey[k+2-c] - 1 for c in range(k+2)))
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
                if k == 0 and K <= 18:
                    J = max(J, lower_J(m, outside, h, x))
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
                if delta <= 0:
                    assert d==29 and M in certified.get(h,()), (d,h,M,x,J,delta)
                    continue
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
    if sys.argv[1:] == ['proper']:
        verify_ordinary({},14,28)
    else:
        certified, row = verify_advanced()
        assert row is not None and row[0]>0
        print('Smallest advanced margin',row,flush=True)
        verify_ordinary(certified,29 if sys.argv[1:]==['maximum'] else 14)
