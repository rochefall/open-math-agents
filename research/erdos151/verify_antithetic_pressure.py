"""Exact finite certificates for maximum protected degree two through order 136."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from verify_protected_pressure import corrections, counts, ramsey


@lru_cache(None)
def vertex_score(d,b,e,r):
    D=d-b
    coef=counts(D,e,max(0,D-1))
    if coef is None:
        return None
    p=sum(F(ij,(D+1)*comb(D,j)) for j,ij in enumerate(coef))
    if b==0:
        return p
    q=sum(F(ij*sum(comb(D+1,h) for h in range(j+1,D+2)),
            2**(D+1)*(D+1)*comb(D,j)) for j,ij in enumerate(coef))
    def adjusted(t,r):
        t=min(t,F(1,r)) if r else t
        return t-r*t*t/2
    u,v=adjusted(p,b),adjusted(q,b-1)
    probabilities=(F(2*b,5),F(b,2)) if r==2 else (F(b,r+1),)
    return min((1-pi)*u+pi*v for pi in probabilities)


def row(n,m,slope,r=2):
    total=0; worst=None
    for d in range(m+1):
        for b in range(min(r,d)+1):
            z,budget,_=corrections(n,m,r,d,b)
            if r>=3:
                k=m-d
                r4=(1,4,9)[k] if k<=2 else 9+sum(ramsey(t) for t in range(4,k+2))
                new_z=min(z,r4-1)
                budget-=6*(z-new_z)
                z=new_z
            for e in range((d-b)**2//4+1):
                score=vertex_score(d,b,e,r)
                if score is None:continue
                upper=min(d*m,(budget+2*d*m-4*e)//2,
                          d*(m+1)-2*(n-1)+r*d-b+z-2*e)
                if d==m and r==2:
                    leaf=max(l-max(0,n-3*m+b-1-(m-l)*m-e//4) for l in range(m+1))
                    upper=min(upper,m*m-4*(n-m)-(m-4)+3*m-b+leaf-2*e)
                if upper<0:continue
                total+=upper+1
                gap=n*score-m-slope*(upper-d*(m-d))
                if worst is None or gap<worst[0]:worst=gap,(d,b,e,upper)
    assert worst[0]>0,(n,m,worst)
    print(n,m,r,slope,total,*worst,flush=True)


if __name__=='__main__':
    print('order size protected-degree slope tuple-count strict-margin worst-(d,b,e,X)')
    for n,m in ((111,19),(122,20),(131,21)):
        row(n,m,F(1,10))
    for n,m in ((65,13),(73,14),(82,15),(92,16),(100,17)):
        row(n,m,F(1,10),3)
