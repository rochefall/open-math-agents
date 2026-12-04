"""Exhaust all local contact diagrams of two disjoint blockers and their anchors."""
from itertools import combinations, product

V=set(range(8)); F=frozenset((0,1)); G=frozenset((2,3))
def configs(root, other, typ):
    a,b=sorted(root)
    if typ=='Q':
        for x in sorted(V-root):
            yield [(root|{x},set(root),set(),x)]
    elif typ=='R1':
        for x in sorted(V-root-other):
            yield [(root|{x},{a},{frozenset((a,x))},x)]
    else:
        for x,y in product(sorted(V-root-other),repeat=2):
            if x!=y:
                yield [(root|{x},{a},{frozenset((a,x))},x),
                       (root|{y},{b},{frozenset((b,y))},y)]


def run():
    total=bad=0
    stats={}
    for t,u in product(('Q','R1','R2'),repeat=2):
        total_type=bad_type=0
        for A,B in product(configs(F,G,t), configs(G,F,u)):
            forced={F,G}.union(*(extra for C,D,extra,x in A+B))
            def blockers(C): return {e for e in forced if e<=C}
            if any(blockers(C)!=({F}|extra) for C,D,extra,x in A): continue
            if any(blockers(C)!=({G}|extra) for C,D,extra,x in B): continue
            if blockers(F|G)!={F,G}: continue
            total_type+=1
            # A forbidden common S-edge forces nonadjacency of two anchors.
            # Otherwise try every legal endpoint to remove from either blocker.
            def works(a,b):
                C,D,E,x=a; K,H,J,y=b
                return any(e<=C&K for e in forced) or any(
                    not ((C&K)-{i,j}) for i,j in product(D,H))
            augments=any(works(a,b) for a,b in product(A,B))
            if augments: continue
            bad_type+=1
            assert 'R2' not in (t,u)
            if t==u:
                assert A[0][3] == B[0][3] and A[0][3] not in F|G
            elif t=='Q':
                assert A[0][3] in B[0][0]-B[0][1]
            else:
                assert B[0][3] in A[0][0]-A[0][1]
        total+=total_type;bad+=bad_type
        stats[(t,u)]=(total_type,bad_type)
    print("Local anchor pairs: compatible patterns, patterns with surviving shared contact")
    for key,x in stats.items(): print(key,*x)
    print("Totals",total,bad)


if __name__=='__main__': run()
