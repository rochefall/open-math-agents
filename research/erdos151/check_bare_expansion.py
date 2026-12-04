"""Independent bit-set verification on all labeled K4-free graphs through order six."""
from itertools import combinations


count = getattr(int, "bit_count", lambda s: bin(s).count("1"))


def vertices(s):
    while s:
        v = s & -s
        yield v.bit_length()-1
        s ^= v

def check(n):
    full=(1<<n)-1
    pairs=list(combinations(range(n),2))
    graphs=sets=centers=0
    for code in range(1<<len(pairs)):
        N=[0]*n
        for idx in vertices(code):
            x,y=pairs[idx]
            N[x]|=1<<y
            N[y]|=1<<x
        forbidden=[]
        bare=[0]*n
        k4=False
        for idx in vertices(code):
            x,y=pairs[idx]
            pages=N[x]&N[y]
            xy=(1<<x)|(1<<y)
            if not pages:
                forbidden.append(xy)
                bare[x]|=1<<y
                bare[y]|=1<<x
            for z in vertices(pages):
                if z>y:
                    forbidden.append(xy|(1<<z))
                k4 |= bool(N[z]&pages)
        if k4:
            continue
        graphs+=1
        r=max(count(neigh) for neigh in bare)
        free=[s for s in range(1<<n) if not any((s&f)==f for f in forbidden)]
        m=max(count(s) for s in free)
        D=max(count(w) for w in N)
        for S in free:
            if count(S)!=m:
                continue
            sets+=1
            U=full^S
            outside=list(vertices(U))
            B={t for t in outside if bare[t]&S}
            l=sum(count(N[t]&S)==1 for t in outside)
            E=[(x,y) for x,y in pairs if (S>>x)&(S>>y)&1 and (N[x]>>y)&1]
            e=len(E)
            K={t: {(x,y) for x,y in E if (N[t]>>x)&(N[t]>>y)&1} for t in outside}
            p=sum(bool(K[t]) and count(N[t]&S)==2 for t in outside)
            h=e-p
            soft={t for t in B if count(bare[t]&S)==1 and count(N[t]&S)<=2}
            g=len(soft)
            assert l<=g and g+2*p<=m
            for t in outside:
                if t not in B and len(K[t])==1:
                    x,y=next(iter(K[t]))
                    assert all(not bare[w]&((1<<x)|(1<<y)) for w in soft)
                if r<=2 and l==m and t not in B:
                    assert len(K[t])>=3
            alpha=max(count(s) for s in range(1<<n) if not s&~S and not any((s>>x)&(s>>y)&1 for x,y in E))
            assert 2*p+l<=m
            b=len(B)
            assert 4*(n-m)+h<=m*D+sum(4-count(N[t]&S) for t in B)-sum(max(0,count(N[t]&S)-4) for t in outside if t not in B)
            for v in [None]+[i for i in outside if N[i]==S]:
                j=int(v is not None)
                a=int(v in B)
                centers+=j
                if m>=4:
                    assert h<=m*D+2*b+l-4*(n-m)-j*(m-4)-2*j*a
                    assert h<=m*D+r*m+g+l-4*(n-m)-j*(m-4)-j*a
                T=[t for t in outside if t not in B and t!=v]
                P=m-alpha-j*(1-a)
                if e:
                    assert all(sum(row in K[t] for t in T)<=P for row in E)
                one=sum(len(K[t])==1 for t in T)
                assert one<=min(e,(m-l)**2//4)
                assert 2*len(T)<=e*P+one
    return graphs,sets,centers

if __name__=='__main__':
    print('order, K4-free graphs, maximum free sets, choices of neighborhood center')
    for n in range(1,7):
        print(n,*check(n))
