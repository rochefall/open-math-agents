"""Weighted forest check for 204 vertices with uniform cover twelve."""
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
from pathlib import Path
import json

from verify_conditioned_links import balanced_pairs, maximum_pairs, choose, counts
from verify_forest_repair import integrated_power, multiply, weight_vectors
from verify_weighted_stars import upper_counts, weighted_recurrence
from verify_204_page_bounds import bound

@lru_cache(None)
def book_weight(s):
    p=[1]
    for _ in range(15):
        p=multiply(p,[1,-1,1])
    p=[1-p[0]]+[-a for a in p[1:]]
    for _ in range(11):
        p=multiply(p,[1,0,-1])
    return sum(a*integrated_power(29,s,j) for j,a in enumerate(p) if a)/30

def columns(e,B,marked,lo,hi):
    result=[]
    for k in range(B+1):
        r=28-k
        for f in range(max(0,e-k-k*min(r,B-1),e-k*B),min(e-k,r*r//4,B*r-e+k)+1):
            if upper_counts(r,f,B) is None:continue
            a,b,z=e-f,e-k+f,choose(k,2)
            if not k<=a<=k*B or not 0<=b<=r*B:continue
            minimum=z+balanced_pairs(k,a)+balanced_pairs(r,b)
            maximum=z+maximum_pairs(k,a,B,1)+maximum_pairs(r,b,B)
            if minimum>hi or maximum<lo:continue
            v=counts(r,f,B)
            if v is None:continue
            ordinary=k*sum(c*w for c,w in zip(v,marked[1:]))
            increment=sum(c*book_weight(j+1)/(j+1) for j,c in enumerate(v) if k and c)
            for mass in {0,min(15*k,72-max(12,k))}:
                result.append(((k,z,f,mass),ordinary+mass*increment))
    return result

def verify_edge(e,bands,requested):
    d=29;B=d-(348+e+29)//30
    ordinary,marked=weight_vectors(d,e,12)
    den=lcm(*(x.denominator for x in ordinary));w=tuple(int(den*x) for x in ordinary)
    oracle=weighted_recurrence(w); v=counts(d,e,B)
    raw=sum(a*b for a,b in zip(v,w))
    xj=[(x,bound(d,174,e,x)) for x in range(146-2*e)]
    certified=set();worst=None;bad=[]
    for lo,hi,directions in bands:
        todo=[M for M in requested if lo<=M<=hi]
        if not todo:continue
        rows=columns(e,B,marked,lo,hi)
        if not rows:certified.update(todo);continue
        assert directions
        planes=[]
        for nums in directions:
            u=tuple(F(t,10**10) for t in nums)
            c=min(cost-sum(a*b for a,b in zip(col,u)) for col,cost in rows)
            planes.append((d*c+2*e*u[0]+(d-2)*e*u[2],u[1]-2*u[2],u[3]))
        for M in todo:
            need,x,J=max((29+F(1,8)*x+F(9,500)*(M-J)-204*max(a+b*M+c*(2*J) for a,b,c in planes),x,J)
                         for x,J in xj)
            val=raw+w[3]*max(0,choose(d,3)-(d-2)*e+M-v[3])
            if 204*val<=den*need:
                refined=oracle(d,d,e,B,M)
                if refined is None:certified.add(M);continue
                val=max(val,refined)
            row=(F(204*val,den)-need,e,M,x,J)
            if worst is None or row<worst:worst=row
            if row[0]<=0:bad.append(row)
            else:certified.add(M)
    print('stars',e,'checked',len(certified),'failures',len(bad),'worst',worst,flush=True)
    return certified,worst,bad


MOMENT_RANGES = {58: (240, 248), 59: (235, 269), 60: (218, 298), 61: (211, 339), 62: (214, 352), 63: (215, 370), 64: (222, 394), 65: (230, 416), 66: (238, 443), 67: (246, 453), 68: (254, 465), 69: (262, 478), 70: (287, 481), 71: (299, 494), 72: (303, 514)}

if __name__ == '__main__':
    import sys
    directions=json.loads(Path(__file__).with_name('star_directions_204.json').read_text())
    edges=[int(v) for v in sys.argv[1:]] or sorted(MOMENT_RANGES)
    for e in edges:
        lo,hi=MOMENT_RANGES[e]
        requested=set(range(lo,hi+1))
        certified,worst,bad=verify_edge(e,directions[str(e)],requested)
        assert not bad and certified==requested, (e,bad,requested-certified)
