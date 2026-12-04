"""Check the global diamond identity and local unique-blocker bounds on labeled hosts."""
from fractions import Fraction
from itertools import combinations
from math import comb

pop=getattr(int,'bit_count',lambda n: bin(n).count('1'))
def subsets(s):
    a=s
    while True:
        yield a
        if a==0:return
        a=(a-1)&s

def vertices(s):
    while s:
        bit=s&-s
        yield bit.bit_length()-1
        s^=bit

def audit(n):
    V=(1<<n)-1
    pairs=list(combinations(range(n),2))
    total=saturated=unique_instances=diamonds=0
    for encoded in range(1<<len(pairs)):
        N=[0]*n
        for i in vertices(encoded):
            x,y=pairs[i];N[x]|=1<<y;N[y]|=1<<x
        edges=[a for a in pairs if N[a[0]]>>a[1]&1]
        bits=[(1<<x)|(1<<y) for x,y in edges]
        def inside(s):return sum((s&e)==e for e in bits)
        if any(inside(N[x]&N[y]) for x,y in edges):continue
        total+=1
        tlist=[(1<<x)|(1<<y)|(1<<z) for x,y in edges for z in vertices(N[x]&N[y]) if z>y]
        m=max(pop(s) for s in subsets(V) if not any((s&t)==t for t in tlist))
        lhs=sum(comb(pop(N[x]&N[y]),2) for x,y in edges)
        rd={a:inside(N[a[0]]&N[a[1]]) for a in pairs if not N[a[0]]>>a[1]&1}
        rhs=sum(rd.values());assert lhs==rhs
        diamonds+=rhs
        issat=all(rd.values());saturated+=issat
        Msum=Wsum=0
        for v in range(n):
            S=N[v];d=pop(S);k=m-d;e=inside(S)
            bookmoment=sum(comb(pop(S&N[s]),2) for s in vertices(S))
            i3=sum(pop(A)==3 and not inside(A) for A in subsets(S))
            assert i3==comb(d,3)-(d-2)*e+bookmoment
            Msum+=bookmoment
            U=[x for x in vertices(V^S^(1<<v)) if inside(S&N[x])==1]
            unique_instances+=len(U)
            assert len(U)<=(k+1)*e
            for s in vertices(S):
                T=sum(1<<x for x in U if any(N[s]>>y&1 and S>>y&1 and N[x]>>s&1 and N[x]>>y&1 for y in range(n)))
                alpha=max(pop(A) for A in subsets(T) if not inside(A))
                assert alpha<=k+1
            if issat:Wsum+=2*(n-d-1)-len(U)
        assert Msum==2*rhs
        if issat:assert Msum>=Wsum
    return total,saturated,diamonds,unique_instances

if __name__=='__main__':
    print('n, K4-free, saturated, diamonds across hosts, unique outsider instances')
    for n in range(1,7):print(n,*audit(n),flush=True)
