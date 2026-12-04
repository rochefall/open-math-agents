"""Replay the proper-degree rows at (179,27) and (192,28), given book cap 17."""
from fractions import Fraction
from sys import argv
from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights,
                                      ramsey_table)


def verify(n, m, book=17):
    minimum = (2*(n-1)+m)//(m+1)
    ramsey = ramsey_table(m+2, False)
    worst = None
    checked = 0
    for d in range(m-1, minimum-1, -1):
        k, outside = m-d, n-d-1
        den, weights = priority_weights(d)
        cap = m*m-k*k-4*outside
        max_e = min(d*d//4, d*book//2, (d*m+d-2*(n-1))//2, cap//2)
        for e in range(max_e, -1, -1):
            x = min(d*(m-minimum), d*m+d-2*(n-1)-2*e, cap-2*e)
            J = 2*outside - min(outside, (k+1)*e, d*(ramsey[k+2]-1)//2)
            base = counts(d,e,book)
            if base is None:
                continue
            raw = sum(w*c for w,c in zip(weights,base))
            for M in range(balanced_pairs(d,2*e),maximum_pairs(d,2*e,book)+1):
                target = 50*m+8*(x-d*k)+M-J
                triples = choose(d,3)-(d-2)*e+M
                score = raw+weights[3]*max(0,triples-base[3])
                if 50*n*score <= target*den:
                    improved = conditioned_weight(d,d,e,book,M)
                    if improved is None:
                        continue
                    score = max(score,improved)
                delta = 50*n*score-target*den
                assert delta>0, (n,d,e,M,x,J,delta)
                row = (Fraction(delta,50*den),d,e,M,x,J)
                worst = min(row,worst) if worst else row
                checked += 1
        conditioned_weight.cache_clear()
        deletion_choices.cache_clear()
    print(n, m, checked, worst, flush=True)
    return checked, worst


if __name__ == '__main__':
    for n in map(int,argv[1:] or (179,192)):
        verify(n,{179:27,192:28}[n])
