"""Exact maximum-link discharging for orders 179 and 192 with fixed rational duals."""
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from pathlib import Path
import sys
import verify_conditioned_links as cond
from verify_forest_repair import integrated_power, multiply, weight_vectors
from verify_mixed_pair_pressure import basic_scalar, scalar
from verify_rooted_index import lower_J
from verify_proper_contact import verify as verify_proper


SCALE = 10**12


@lru_cache(None)
def shapes(m,K):
    result=[]
    for j in range(K+1):
        for w in range(j+1):
            H=j-w
            for X in range(K-j+1):
                for p in range((m-j)//2+1):
                    for b in range(max(w,X), min(4*X+3*w+5*H,m-2*p-j)+1):
                        result.append((H,w,j,X,p,b,m-2*p-j-b))
    return result


@lru_cache(None)
def incidence_lower(m,O,e,x):
    K=m*m-4*O-2*e-x
    assert K>=0
    result=max(2*O-min(e,m,(m+4*K)//2),basic_scalar(m,O,e,K),scalar(m,O,e,K))
    if K<=8:
        result=max(result,lower_J(m,O,e,x))
        best=None
        for H,w,j,X,p,b,r in shapes(m,K):
            U=p+b
            directed=8*(O-U-r-K+j-2*w)-m*(m-1)+2*e-(m-1)*H-b-w+6*X
            unordered=4*(O-U-r-K+j+X)-6*j-comb(m,2)+e-comb(b+j,2)
            J=2*O-U+max(0,(directed+5)//6,(unordered+1)//2)
            best=J if best is None else min(best,J)
        result=max(result,best)
    return result


@lru_cache(None)
def book_coefficients(m,q):
    b=[1]
    for _ in range(16):
        b=multiply(b,[1,-1,1])
    b=[1-b[0]]+[-a for a in b[1:]]
    for _ in range(q-1):
        b=multiply(b,[1,0,-1])
    return tuple(sum(a*integrated_power(m,j+1,i) for i,a in enumerate(b))/(32*(j+1))
                 for j in range(m-1))


def columns(n,m,e,q,B):
    core,exact_degree=weight_vectors(m,e,q)
    # Floor after each sum, not coefficientwise, to avoid amplifying
    # the rounding error by the number of independent sets.
    exact_book=book_coefficients(m,q)
    result=[]
    for k in range(min(B,e)+1):
        r=m-1-k
        lower=max(0,e-k-k*min(r,B-1),e-k*B)
        upper=min(e-k,r*r//4,r*B-e+k)
        for f in range(lower,upper+1):
            if not (k<=e-f<=k*B and 0<=e-k+f<=r*B):
                continue
            exterior=cond.counts(r,f,B)
            if exterior is None:
                continue
            ordinary=k*sum(a*b for a,b in zip(exterior,exact_degree[1:]))
            additional=sum(a*b for a,b in zip(exterior,exact_book)) if k else 0
            cap=min(16*k,(m*m-4*(n-m-1))//2-k)
            for pages in {0,cap}:
                rhs=(k,comb(k,2),f,pages)
                result.append((rhs,int(SCALE*(ordinary+pages*additional))))
    return core,exact_degree,result


def cover_loss(m,B,degree):
    # The complement on m-1 vertices has clique number at most B.
    group,rest=divmod(m-1,B)
    turan=[1]
    for i in range(B):
        turan=multiply(turan,[1,group+int(i<rest)])
    credits=[degree[0]]
    for a in degree[1:]:
        credits.append(a-credits[-1])
    assert min(credits)>=0
    return sum(a*c for a,c in zip(turan[1:],credits[1:]))


def fixed_planes():
    out={}
    path=Path(__file__).with_name('repaired_order_planes.txt')
    for line in path.read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        n,e,*u=map(int,line.split())
        assert len(u)==4 and u[3]>=0
        out.setdefault((n,e),[]).append(u)
    return out


def verify_max(n,m,params):
    outside=n-m-1
    ecap=(m*m-4*outside)//2
    worst=None
    checked=0
    ordinary_priority=cond.priority_weights
    try:
        for e in range(ecap,-1,-1):
            B=min(17,m-(2*outside+e+m)//(m+1))
            q=12 if n==192 or 59<=e<=61 else 9
            ws,ds,cols=columns(n,m,e,q,B)
            loss=cover_loss(m,B,ds) if n==179 and q==12 else Fraction(0)
            den=lcm(*(a.denominator for a in ws))
            weights=[int(den*a) for a in ws]
            cond.conditioned_weight.cache_clear()
            cond.deletion_choices.cache_clear()
            cond.priority_weights=lambda order:(den,weights)
            xj=[(x,incidence_lower(m,outside,e,x)) for x in range(m*m-4*outside-2*e+1)]
            # need(M) is an upper bound sufficient for every actual x and J
            # at this e. Each candidate uses one valid root-plus-book plane.
            bounds=[]
            for uk,um,uf,ub in params[n,e]:
                intercept=min(c-uk*k-um*z-uf*f-ub*b for (k,z,f,b),c in cols)
                shift=Fraction(n*(m*intercept+2*e*uk+(m-2)*e*uf),SCALE)
                offset=max((Fraction(4,25)+n*loss)*x-(Fraction(1,50)+Fraction(2*n*ub,SCALE))*J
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
    planes=fixed_planes()
    for order in map(int,sys.argv[1:] or (179,192)):
        size={179:27,192:28}[order]
        verify_proper(order,size)
        verify_max(order,size,planes)
