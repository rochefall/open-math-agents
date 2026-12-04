"""Replay the exact local-priority certificates and test all small triangle-free links.

Compile integrated_link.cpp and supply its executable as the first argument.
"""
from fractions import Fraction
from itertools import accumulate, combinations
from math import comb
from pathlib import Path
import subprocess
import sys


def make_table(executable, largest, depth):
    text = subprocess.check_output([executable,str(largest),str(largest),'-1',str(depth)],text=True)
    rows = {}
    for line in text.splitlines():
        degree,edges,num,den=map(int,line.split())
        rows.setdefault(degree,{})[edges]=Fraction(num,den)
    return rows


def check_order(rows, n, m, first=Fraction(1,20), later=Fraction(1,20)):
    # Classical Ramsey recurrence, with the parity improvement when both
    # terms are even (an odd regular graph cannot have odd order).
    ramsey=[0,1]
    for t in range(2,35):
        prev=ramsey[-1]
        ramsey.append(prev+t-int(prev%2==0 and t%2==0))
    dmin=(2*(n-1)+m)//(m+1)
    worst, tested = None, 0
    for d in range(dmin,m+1):
        tab=list(accumulate((rows[d].get(e,Fraction(1)) for e in range(d*d//4+1)),min))
        tier=max(2*c+ramsey[m-d+2-c]-1
                 for c in range(m-d+2))
        for x in range(d*(m-dmin)+1):
            e=min(d*d//4, (d*m-x+d-2*(n-1))//2,
                  (2*(d*m-x-4*(n-d)-(d-4))+d*tier)//4)
            if e<0:
                continue
            potential=0 if d==m else -first-later*(m-d-1)
            nonfull=(x+m-dmin-1)//(m-dmin)
            charge=d*potential+later*x-(later-first)*nonfull
            residual=n*tab[e]-m-charge
            row=(residual,d,e,x)
            worst=row if worst is None else min(row,worst)
            tested+=1
    assert worst and worst[0]>0, worst
    print(n,m,'verified',tested,'rows, worst margin',worst,flush=True)


def check_small(rows):
    cases=0
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            adj=[0]*n
            count=0
            for i,(v,w) in enumerate(pairs):
                if mask&(1<<i):
                    adj[v]|=1<<w
                    adj[w]|=1<<v
                    count+=1
            if any(adj[v]&adj[w] for v,w in pairs if adj[v]&(1<<w)):
                continue
            sizes=[0]*(n+1)
            for subset in range(1<<n):
                if not any(subset&(1<<v) and subset&adj[v] for v in range(n)):
                    sizes[bin(subset).count('1')]+=1
            true=sum(Fraction(x,comb(n,i)) for i,x in enumerate(sizes))/(n+1)
            assert rows[n][count]<=true
            cases+=1
    print('Direct enumeration verified',cases,'labeled triangle-free links through order six.',flush=True)


if __name__=='__main__':
    binary=str(Path(sys.argv[1]).resolve())
    if len(sys.argv)>2:
        depth=int(sys.argv[2])
    else:
        depth=26
    rows=make_table(binary,26,depth)
    check_order(rows,161,25,Fraction(3,125),Fraction(1,20))
    check_order(rows,162,25)
    check_order(rows,174,26)
    check_small(rows)
