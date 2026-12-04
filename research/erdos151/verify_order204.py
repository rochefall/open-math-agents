"""Check the finite 204-vertex induced-triangle-free-set certificate."""
import json
from pathlib import Path
from fractions import Fraction
from math import lcm
from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights,
                                      ramsey_table)
from verify_forest_frontier import book_floor
from verify_204_page_bounds import bound as incidence_bound
from verify_star204 import verify_edge

def verify(lo=14, hi=29):
    directions=json.loads(Path(__file__).with_name("star_directions_204.json").read_text())
    advanced_min=None
    n,m,book,slope,diamond = 204,29,16,Fraction(1,8),Fraction(9,500)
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
            link_cap=min(book,d-(2*outside+h+29)//30) if d==D else book
            base = counts(d, h, link_cap)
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
                    J = max(J, incidence_bound(m, outside, h, x))
                charges.append((A*(x-d*(D-d))-C*J, x, J))
            if not charges:
                continue
            extra, x, J = max(charges)
            raw = sum(w*c for w,c in zip(weights,base))
            unresolved=set()
            for M in range(balanced_pairs(d,2*h), maximum_pairs(d,2*h,link_cap)+1):
                target = scale*m + extra + B*M
                triples = choose(d,3) - (d-2)*h + M
                score = raw + weights[3]*max(0,triples-base[3])
                if n*score*scale <= target*den:
                    refined += 1
                    improved = conditioned_weight(d,d,h,link_cap,M)
                    if improved is None:
                        continue
                    score = max(score,improved)
                delta = n*score*scale - target*den
                if delta <= 0:
                    assert d==29,(d,h,M,x,J,delta)
                    unresolved.add(M)
                    continue
                row = (Fraction(delta,scale*den),d,h,M,x,J)

                if worst is None or row < worst:
                    worst = row
                checked += 1
            if unresolved:
                certified, local, bad=verify_edge(h,directions[str(h)],unresolved)
                assert not bad and unresolved <= certified,(h,bad,unresolved-certified)
                if local is not None:
                    advanced_min=local if advanced_min is None else min(advanced_min,local)
        print("degree", d, "minimum", worst, "advanced",advanced_min, flush=True)
        conditioned_weight.cache_clear()
        deletion_choices.cache_clear()
    assert worst is not None
    print(f'n={n} m={m} D={D} book={book} checked={checked} refined={refined} minimum={worst}',flush=True)
    return worst




if __name__ == '__main__':
    import sys
    verify(*(int(v) for v in sys.argv[1:]))
