"""Exhaust every labeled K4-free saturated protected-edge model through order six."""
from itertools import combinations
from math import comb
from fractions import Fraction
from verify_protected_pressure import corrections, ramsey

pop=getattr(int,'bit_count',lambda s:bin(s).count('1'))

def indices(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x^=bit

def subsets(mask):
    a=mask
    while True:
        yield a
        if not a:return
        a=(a-1)&mask

def census(n):
    V=(1<<n)-1; pairs=list(combinations(range(n),2))
    hosts=models=centers=leaf_rows=0
    for graph in range(1<<len(pairs)):
        edges=[pairs[i] for i in indices(graph)]
        bits=[(1<<x)|(1<<y) for x,y in edges]
        N=[0]*n
        for x,y in edges:N[x]|=1<<y;N[y]|=1<<x
        def hasedge(U):return any((U&e)==e for e in bits)
        if any(hasedge(N[x]&N[y]) for x,y in edges):continue
        hosts+=1
        bare=[(x,y) for x,y in edges if not N[x]&N[y]]
        tri=[(1<<x)|(1<<y)|(1<<z) for x,y in edges for z in indices(N[x]&N[y]) if z>y]
        uncovered=[(x,y) for x,y in pairs if not (N[x]>>y)&1 and not hasedge(N[x]&N[y])]
        independent=[not hasedge(U) for U in range(1<<n)]
        for mask in range(1<<len(bare)):
            F=[0]*n;fb=[]
            for i in indices(mask):
                x,y=bare[i]; F[x]|=1<<y; F[y]|=1<<x;fb.append((1<<x)|(1<<y))
            r=max(1,max(map(pop,F)))
            if r>3 or any(not (F[x]&N[y] or F[y]&N[x]) for x,y in uncovered):continue
            models+=1
            m=max(pop(U) for U in range(1<<n) if all(U&f!=f for f in tri+fb))
            true_p=[]
            for v in range(n):
                centers+=1
                S=N[v];W=F[v];d=pop(S);b=pop(W);k=m-d;outside=V^S^(1<<v)
                X=sum(m-pop(N[s]) for s in indices(S));e=sum((S&f)==f for f in bits)
                B={t for t in indices(outside) if S&F[t]}
                Z={t for t in indices(outside) if t not in B and independent[S&N[t]]}
                assert all(N[t]&W for t in Z)
                z,budget,leaf=corrections(n,m,r,d,b)
                assert len(Z)<=z and len(B)<=r*d-b
                if r>=3:
                    r4=(1,4,9)[k] if k<=2 else 9+sum(ramsey(i) for i in range(4,k+2))
                    refined=min(z,r4-1)
                    assert len(Z)<=refined
                    budget-=6*(z-refined)
                    z=refined
                assert 4*e<=2*(d*m-X)+budget
                assert 2*e<=d*(m+1)-X-2*(n-1)+r*d-b+z
                if leaf is not None:
                    leaf_rows+=1
                    assert 2*e<=d*m-X-4*(n-d)-(d-4)+2*(d-b)+leaf
                if r==2 and d==m:
                    paired=0
                    for t in B:
                        if pop(N[t]&S)==1:
                            paired|=N[t]&S
                    active=sum(1<<s for s in indices(S^paired) if N[s]&S)
                    low=[t for t in indices(outside) if t not in B and pop(N[t]&S)<=4]
                    exceptions=[t for t in low if not N[t]&active]
                    assert len(exceptions)<=e//4
                    assert len(low)<=m*(m-pop(paired))+e//4
                    fifth=max(0,n-3*m+b-1-m*(m-pop(paired))-e//4)
                    assert 2*e<=m*m-X-4*(n-m)-(m-4)+3*m-b+pop(paired)-fifth
                core=S^W
                p=sum(Fraction(1,(d-b+1)*comb(d-b,pop(a))) for a in subsets(core) if independent[a])
                true_p.append(p)
            # Pair independence of the retention events on endpoints of F.
            assert all(not (((1<<a)|(N[a]^F[a]))&((1<<b)|(N[b]^F[b])))
                       for i in indices(mask) for a,b in [bare[i]])
            expected=sum(true_p)-sum(true_p[a]*true_p[b] for i in indices(mask) for a,b in [bare[i]])
            assert expected<=m
    return hosts,models,centers,leaf_rows

if __name__=='__main__':
    print('n, K4-free hosts, saturated protected models, vertex budgets, maximum-neighborhood leaf budgets')
    for n in range(1,7):print(n,*census(n),flush=True)
