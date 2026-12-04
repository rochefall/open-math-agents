"""Check mixed triangles under every possible chord and test the resulting exchange bounds."""
from functools import lru_cache
from itertools import combinations
from verify_remote_budget import upper


def mixed_triangles(components):
    old, pages, cross, consecutive = set(),set(),set(),set()
    offset=0
    for edges,cyclic in components:
        vertices=2*edges+(not cyclic)
        sequence=list(range(offset,offset+vertices))
        old.update(sequence[::2])
        pages.update(sequence[1::2])
        for i in range(vertices if cyclic else vertices-1):
            cross.add(frozenset((sequence[i],sequence[(i+1)%vertices])))
        for i in range(vertices if cyclic else vertices-2):
            consecutive.add(frozenset(sequence[(i+j)%vertices] for j in range(3)))
        offset+=vertices

    # Complete both layers, so the mixed triangles found here already include
    # every mixed triangle supported by an arbitrary selection of chords.
    # Same-layer triangles are excluded separately by triangle-freeness.
    def adjacent(a,b):
        return (a in old)==(b in old) or frozenset((a,b)) in cross

    mixed={frozenset(t) for t in combinations(range(offset),3)
           if any(v in old for v in t) and any(v in pages for v in t)
           and all(adjacent(a,b) for a,b in combinations(t,2))}
    assert mixed==consecutive


def word_optimum(length,cyclic):
    # Exhaustive for these small lengths, independent of any formula.
    constraints=[sum(1<<((i+j)%length) for j in range(3))
                 for i in range(length if cyclic else length-2)]
    best=0
    for m in range(1<<length):
        if all(m & t != t for t in constraints):
            best=max(best,bin(m).count('1'))
    return best


def sharp_host(components):
    old_count=1
    z=0
    next_vertex=1
    edges=set()
    gains=0
    def add(a,b):
        edges.add(tuple(sorted((a,b))))
    for length,cycle in components:
        nv=length+(not cycle)
        old=list(range(next_vertex,next_vertex+nv))
        pages=list(range(next_vertex+nv,next_vertex+nv+length))
        next_vertex+=nv+length
        old_count+=nv
        gains+=(length if cycle else length+1)//3
        for i,y in enumerate(pages):
            a,b=old[i],old[(i+1)%nv]
            add(a,b);add(a,y);add(b,y);add(z,y)
            if i+1<length or cycle:
                add(y,pages[(i+1)%length])
    vertices=range(next_vertex)
    def complete(t):return all(p in edges for p in combinations(sorted(t),2))
    assert not any(complete(t) for t in combinations(vertices,4))
    triangles=[t for t in combinations(vertices,3) if complete(t)]
    assert all(any(a in t and b in t for t in triangles) for a,b in edges)
    masks=[sum(1<<x for x in t) for t in triangles]
    maximum=max(bin(S).count('1') for S in range(1<<next_vertex)
                if all(S&t!=t for t in masks))
    assert maximum==old_count+max(0,gains-1)


def small_graphs():
    tested=eligible=tight=0
    @lru_cache(None)
    def shape_bound(m,k):
        return upper(m,k)
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for E in range(1<<len(pairs)):
            adj=[0]*n
            edges=[]
            for i,(a,b) in enumerate(pairs):
                if E>>i&1:
                    adj[a]|=1<<b;adj[b]|=1<<a;edges.append((a,b))
            triangles=[(a,b,c) for a,b in edges for c in range(b+1,n)
                       if adj[a]&adj[b]&(1<<c)]
            if any(adj[a]&adj[b]&adj[c] for a,b,c in triangles):continue
            tested+=1
            tri=[(1<<a)|(1<<b)|(1<<c) for a,b,c in triangles]
            m=max(bin(s).count('1') for s in range(1<<n) if all(s&t!=t for t in tri))
            for v,S in enumerate(adj):
                if bin(S).count('1')!=m:continue
                eligible+=1
                L=[(a,b) for a,b in edges if S&(1<<a) and S&(1<<b)]
                outside=[t for t in range(n) if not (S|(1<<v)) & (1<<t)]
                T=b=p=r=excess=0
                for t in outside:
                    X=adj[t]&S
                    contact=bin(X).count('1')
                    blocks=sum(int(bool(X&(1<<a) and X&(1<<b))) for a,b in L)
                    assert blocks>=1
                    T+=contact
                    if blocks==1:
                        b+=1
                        p+=int(contact==2)
                        excess+=max(contact-3,0)
                    else:
                        r+=int(contact==3)
                        excess+=max(contact-4,0)
                K=T-4*len(outside)+m
                j=m-b-p-r
                assert j>=0 and K==j+excess
                if K<=4:
                    tight+=1
                    assert b<=shape_bound(m,K)
    print('Labeled K4-free graphs, maximum link sets, and sites with K<=4:',
          tested,eligible,tight)


if __name__=='__main__':
    for edges in range(1,13):
        mixed_triangles([(edges,False)])
        if edges>=4:mixed_triangles([(edges,True)])
        mixed_triangles([(2,False),(max(4,edges),True),(3,False)])
    for L in range(3,17):
        assert word_optimum(L,False)==(2*L+2)//3
        if L>=8 and L%2==0:
            assert word_optimum(L,True)==2*L//3
    sharp_cases=[[(l,False)] for l in range(2,7)]+[[(l,True)] for l in range(4,7)]
    sharp_cases += [[(2,False),(4,True)],[(2,False),(2,False)],[(4,True),(4,True)]]
    for components in sharp_cases:sharp_host(components)
    print('Mixed triangles under all chord choices and 11 sharp constructions verified.')
    small_graphs()
