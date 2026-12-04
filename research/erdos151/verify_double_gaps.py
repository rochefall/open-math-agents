"""Generate nontrivial pinned two-center extensions using paired length-two gaps."""
from collections import Counter, defaultdict
from itertools import product
from verify_center_threads import extend, key


def check(q):
    c, d, h, t = range(4)
    next_vertex = 4
    adj = defaultdict(set)
    bits = {}

    def fresh():
        nonlocal next_vertex
        v = next_vertex
        next_vertex += 1
        return v

    def put(i, j, b):
        e = key(i,j)
        assert bits.get(e,b) == b
        bits[e] = b
        adj[i].add(j)
        adj[j].add(i)

    def octa(i,j,r):
        ia,jb,v,w = (fresh() for _ in range(4))
        for a in (i,ia):
            for b in (j,jb):
                put(a,b,r)
            for z in (v,w):
                put(a,z,1-r)
        for b in (j,jb):
            for z in (v,w):
                put(b,z,r)

    for i in range(q):
        p,w = fresh(),fresh()
        feasible = set()
        for rims in product((0,1),repeat=2):
            if extend(rims,0,1) and extend(rims,1,0):
                feasible.add(rims)
        assert feasible == {(0,0),(1,1)}
        r = i%2
        for a,b in [(c,0),(d,1)]:
            assignment = extend([r,r],b,1-b)
            for x, color in zip((h,p,t),assignment):
                put(a,x,color)
        put(h,p,r)
        put(p,t,r)
        put(p,w,1-r)
        for x in (h,t):
            put(x,w,r)
            octa(x,w,r)
    books = Counter({e:0 for e in bits})
    triangles = 0
    for x in adj:
        for y in adj[x]:
            if y<=x:
                continue
            for z in adj[x]&adj[y]:
                if z<=y:
                    continue
                assert not (adj[x]&adj[y]&adj[z])
                edges = key(x,y),key(x,z),key(y,z)
                assert len({bits[e] for e in edges}) == 2
                books.update(edges)
                triangles += 1
    assert min(books.values()) == 2
    assert {e for e,v in books.items() if v>3} == {key(a,b) for a in (c,d) for b in (h,t)}
    assert max(books.values()) == q
    return len(adj), len(bits), triangles


if __name__ == '__main__':
    for q in [4,13,30,100]:
        n,m,t = check(q)
        print(f'{q} paired short gaps force equal rims on each pair: vertices={n}, edges={m}, triangles={t}, min book=2, max book={q}')
