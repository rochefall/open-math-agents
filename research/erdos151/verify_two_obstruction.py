"""Check every small partner multiset; brute-force selected realization hosts."""
from itertools import combinations, combinations_with_replacement


def subsets(U):
    for d in range(len(U)+1):
        yield from map(frozenset, combinations(U,d))


def cover_number(E):
    V = set().union(*E) if E else set()
    return next(len(A) for A in subsets(V) if all(A & e for e in E))


def verify(m, max_pages, actual_graph=False):
    S = frozenset(range(m))
    f = frozenset((0,1))
    choices = [None]+[frozenset(e) for e in combinations(S,2) if frozenset(e) != f]
    tested = accepted = sharp = replay = 0
    for k in range(1,max_pages+1):
        for ids in combinations_with_replacement(range(len(choices)),k):
            labels = [choices[i] for i in ids]
            E = {f} | {e for e in labels if e is not None}
            if any(all(frozenset(p) in E for p in combinations(a,2)) for a in combinations(S,3)):
                continue
            tested += 1
            # Actual graph has exactly the listed blockers unless making both
            # ends of an additional edge visible in a specified contact set.
            contacts = [f | (e or set()) for e in labels]
            if any(any(g <= C and g != f and g != e for g in E)
                   for C,e in zip(contacts,labels)):
                continue
            def admissible(endpoint):
                residual = [g for g in labels if g is not None and endpoint not in g]
                return k <= 1 + cover_number(residual)
            maximum = all(admissible(b) for b in f)
            if actual_graph:
                outside = list(range(m,m+k))
                triangles = [e | {t} for t,C in zip(outside,contacts) for e in E if e<=C]
                vertices = tuple(range(m+k))
                # The all-page deficit suffices: adding one new page puts
                # at most one new obstacle beyond f into any chosen cover.
                optimal = k - min(1+cover_number(
                    [g for g in labels if g is not None and s not in g]) for s in f)
                size = max(len(T) for T in subsets(vertices) if not any(tri<=T for tri in triangles))
                assert size == m+max(0,optimal)
                replay += 1
            if not maximum:
                continue
            accepted += 1
            assert k <= m//2
            sharp += int(k == m//2)
            disjoint = [g for g in labels if g is not None and not (g & f)]
            degrees = [sum(int(bool(g & h)) for j,h in enumerate(disjoint) if i!=j)
                       for i,g in enumerate(disjoint)]
            assert sorted(d for d in degrees if d) in ([],[1,1],[1,1,2])
    print(m,k,tested,accepted,sharp,replay)


if __name__ == '__main__':
    print('m,maximum tested pages,triangle-free partner multisets,admissible,'
          'attaining floor(m/2),brute-force host replays')
    verify(4,5,True)
    verify(5,4,True)
    verify(6,6)
