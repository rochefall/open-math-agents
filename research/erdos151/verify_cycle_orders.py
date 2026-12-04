"""Exact proper and maximum link proofs at orders 178 and 191."""
from fractions import Fraction
from math import comb, lcm
import sys
import verify_conditioned_links as cond
from verify_repaired_orders import columns, cover_loss, fixed_planes, SCALE
from verify_204_page_bounds import bound


def cap_columns(n,m,cols):
    # A global lower bound on the cover of the ambient link gives
    # k+f' >= max(k,q0) in the upper bound on the attached page mass.
    q0=8 if n==178 else 12
    emax=(m*m-4*(n-m-1))//2
    zero={(k,z,f):v for (k,z,f,b),v in cols if b==0}
    tightened=[]
    for (k,z,f,b),v in cols:
        t=min(b,emax-q0)
        if b:
            intercept=zero[k,z,f]
            v=intercept+(v-intercept)*t//b
        tightened.append(((k,z,f,t),v))
    return tightened


def proper(n, m, slope, book=17):
    minimum = (2*(n-1)+m)//(m+1)
    ramsey = cond.ramsey_table(m+2, False)
    worst = None
    checked = 0
    for d in range(m-1, minimum-1, -1):
        k, outside = m-d, n-d-1
        den, weights = cond.priority_weights(d)
        cap = m*m-k*k-4*outside
        max_e = min(d*d//4, d*book//2, (d*m+d-2*(n-1))//2, cap//2)
        for e in range(max_e, -1, -1):
            x = min(d*(m-minimum), d*m+d-2*(n-1)-2*e, cap-2*e)
            J = 2*outside - min(outside, (k+1)*e, d*(ramsey[k+2]-1)//2)
            base = cond.counts(d,e,book)
            if base is None:
                continue
            raw = sum(w*c for w,c in zip(weights,base))
            for M in range(cond.balanced_pairs(d,2*e),cond.maximum_pairs(d,2*e,book)+1):
                target = 1000*m+int(1000*slope)*(x-d*k)+20*(M-J)
                triples = cond.choose(d,3)-(d-2)*e+M
                score = raw+weights[3]*max(0,triples-base[3])
                if 1000*n*score <= target*den:
                    improved = cond.conditioned_weight(d,d,e,book,M)
                    if improved is None:
                        continue
                    score = max(score,improved)
                delta = 1000*n*score-target*den
                assert delta>0, (n,d,e,M,x,J,delta)
                row = (Fraction(delta,1000*den),d,e,M,x,J)
                worst = min(row,worst) if worst else row
                checked += 1
        cond.conditioned_weight.cache_clear()
        cond.deletion_choices.cache_clear()
    print(n, m, checked, worst, flush=True)
    return checked, worst



def max_rows(n,m,slope,params):
    outside=n-m-1
    ecap=(m*m-4*outside)//2
    worst=None
    checked=0
    ordinary_priority=cond.priority_weights
    try:
        for e in range(ecap,-1,-1):
            B=min(17,m-(2*outside+e+m)//(m+1))
            q=12 if n==191 or e>=55 else 8
            ws,ds,cols=columns(n,m,e,q,B)
            cols=cap_columns(n,m,cols)
            loss=cover_loss(m,B,ds) if n==178 and q==12 else Fraction(0)
            den=lcm(*(a.denominator for a in ws))
            weights=[int(den*a) for a in ws]
            cond.conditioned_weight.cache_clear()
            cond.deletion_choices.cache_clear()
            cond.priority_weights=lambda order:(den,weights)
            xj=[(x,bound(m,outside,e,x)) for x in range(m*m-4*outside-2*e+1)]
            # need(M) is an upper bound sufficient for every actual x and J
            # at this e. Each candidate uses one valid root-plus-book plane.
            bounds=[]
            for uk,um,uf,ub in params[n+1,max(0,e-2)]:
                intercept=min(c-uk*k-um*z-uf*f-ub*b for (k,z,f,b),c in cols)
                shift=Fraction(n*(m*intercept+2*e*uk+(m-2)*e*uf),SCALE)
                offset=max((slope+n*loss)*x-(Fraction(1,50)+Fraction(2*n*ub,SCALE))*J
                           for x,J in xj)
                bounds.append((m+offset-shift,Fraction(1,50)-Fraction(n*(um-2*uf),SCALE)))
            base=cond.counts(m,e,B)
            if base is None:
                continue
            raw=sum(a*b for a,b in zip(base,weights))
            for M in range(cond.balanced_pairs(m,2*e),cond.maximum_pairs(m,2*e,B)+1):
                need=min(a+b*M for a,b in bounds)
                triples=comb(m,3)-(m-2)*e+M
                score=raw+weights[3]*max(0,triples-base[3])
                if n*score*need.denominator<=den*need.numerator:
                    improved=cond.conditioned_weight(m,m,e,B,M)
                    if improved is None:
                        continue
                    score=max(score,improved)
                margin=Fraction(n*score,den)-need
                assert margin>0,(n,e,M,margin)
                row=(margin,e,M)
                worst=row if worst is None else min(worst,row)
                checked+=1
    finally:
        cond.priority_weights=ordinary_priority
        cond.conditioned_weight.cache_clear()
        cond.deletion_choices.cache_clear()
    print(n,m,'maximum',checked,worst,flush=True)
    return checked,worst



if __name__=='__main__':
    params=fixed_planes()
    for n in map(int,sys.argv[1:] or (178,191)):
        m,slope={178:(27,Fraction(133,1000)),191:(28,Fraction(4,25))}[n]
        proper(n,m,slope)
        max_rows(n,m,slope,params)
