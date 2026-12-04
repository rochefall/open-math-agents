"""Exact finite slope certificates for the protected-edge saturation argument.
Place verify_link_quartets.py next to this file, or give its directory as argv[1].
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path

here=Path(__file__).resolve().parent
if len(sys.argv)>1:
    sys.path.insert(0,sys.argv[1])
elif not (here/'verify_link_quartets.py').exists():
    sys.path.insert(0,str(here.parents[2]/'outputs'))
from verify_link_quartets import counts


def ramsey(t):
    """Upper bounds on R(3,t) from known small values and Ramsey recursion."""
    values=[0,1,3,6,9,14,18,23,28,36]
    while t>=len(values):
        values.append(values[-1]+len(values))
    return values[t]


@lru_cache(None)
def retention(d,e,b):
    order=d-b
    coefficients=counts(order,e,max(order-1,0))
    if coefficients is None:
        return None
    p=sum(Fraction(ij,(order+1)*comb(order,j)) for j,ij in enumerate(coefficients))
    assert 0<=p<=1
    if b:
        p=min(p,Fraction(1,b))
    return p-Fraction(b,2)*p*p


@lru_cache(None)
def corrections(n,m,r,d,b):
    k=m-d
    z=min(n-d-1,b*(m-1),b*(ramsey(k+1)-1))
    tier=max(2*c+4*g+ramsey(k+2-c-g)-1
             for g in range(min(r,k+1)+1) for c in range(k+2-g))
    budget=2*(-4*(n-d)-(d-4)+r*d-b+3*z)+(d-b)*tier+4*b*min(r-1,k+1)
    leaf=None
    if r==1 and d==m:
        zmin=n-2*m+b-1
        leaf=max(l-max(0,zmin-((m-b-l)*(m+1))//2) for l in range(m-b+1))
    return z,budget,leaf


def certificate(n,m,r,slope):
    worst=None
    checked=0
    for d in range(m+1):
        for b in range(min(d,r)+1):
            z,budget,leaf=corrections(n,m,r,d,b)
            for e in range((d-b)**2//4+1):
                p=retention(d,e,b)
                if p is None:
                    continue
                # Every x inequality is an upper bound. The slope is
                # nonnegative, so check the largest feasible integer x.
                upper=min(d*m, (budget+2*d*m-4*e)//2,
                          d*(m+1)-2*(n-1)+r*d-b+z-2*e)
                if leaf is not None:
                    upper=min(upper,d*m-4*(n-d)-(d-4)+2*(d-b)+leaf-2*e)
                if upper<0:
                    continue
                checked+=upper+1
                margin=n*p-m-slope*(upper-d*(m-d))
                if worst is None or margin<worst[0]:
                    worst=margin,(d,b,e,upper)
    assert worst is not None and worst[0]>0,(n,m,r,worst)
    print(n,m,r,slope,checked,*worst,flush=True)
    return worst[0]


if __name__=='__main__':
    print('n m protected-degree slope tested-(d,b,e,X) tuples minimum-margin worst-(d,b,e,X)')
    for n,m in [(111,19),(122,20),(131,21),(137,22),(151,23),(160,24)]:
        certificate(n,m,1,Fraction(1,10))
    certificate(106,18,2,Fraction(1,10))
