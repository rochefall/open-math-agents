"""Necessary integer constraints for the bare-free finite-order bound."""
def candidates(n, m, singleton_allowance=1):
    for delta in range(1, m + 1):
        center = int(delta == m)
        # The forced center has d_S=m and uses one page at each S-edge.
        budget = m * delta - 4*(n-m) - center*(m-4)
        page_cap = ((delta+1)*m - n) // delta
        if budget < 0 or page_cap < center:
            continue
        for dirty in range(budget+1):
            excess = budget-dirty
            # Apart from clean pages, the selected center and vertices with
            # excess, each remaining outside vertex of degree at most five is counted.
            lows = max(0, n - m - m//2 - center - excess//2)
            if 2*lows <= dirty*(page_cap-center+singleton_allowance):
                yield delta, dirty, excess, lows, page_cap

if __name__ == "__main__":
    for m in range(19, 34):
        possible = [n for n in range(m+1, (m*m+4*m)//4 + 1) if list(candidates(n,m))]
        print(f"m={m}, necessary n≤{max(possible, default=m)}")
    for n,m in [(137,22),(138,22),(151,23),(160,24),(161,24),(162,24),
                (163,25),(172,26),(179,27)]:
        print(n,m, list(candidates(n,m))[:4])

def check_local_multi_swaps():
    from itertools import combinations
    cases = 0
    def edge(a, b): return tuple(sorted((a,b)))
    for kind in ("shared_clean", "distinct_clean", "two_clean"):
        if kind == "distinct_clean":
            S = set(range(6))
            base = {(0,1),(2,3),(4,5)}
            optional_S = [(x,y) for x in (2,3) for y in (4,5)]
            contacts = [{0,1,2,3},{0,1,4,5},{2,3},{4,5}]
            deletions = [{0,2,4}]
        elif kind == "shared_clean":
            S = set(range(4))
            base = {(0,1),(2,3)}
            optional_S = []
            contacts = [{0,1,2,3},{0,1,2,3},{2,3}]
            deletions = [{0,2}]
        else:
            S=set(range(4))
            base={(0,1),(2,3)}
            optional_S = [(x,y) for x in (0,1) for y in (2,3)]
            contacts = [{0,1,2,3},{0,1},{2,3}]
            deletions = [{x,y} for x in (0,1) for y in (2,3)]
        extras = list(range(len(S), len(S)+len(contacts)))
        all_pairs = optional_S + list(combinations(extras,2))
        mandatory = base | {edge(s,x) for x,C in zip(extras,contacts) for s in C}
        V = S | set(extras)
        for mask in range(1 << len(all_pairs)):
            E = mandatory | {e for i,e in enumerate(all_pairs) if (mask>>i)&1}
            if any(all(edge(a,b) in E for a,b in combinations(X,2)) for X in combinations(V,4)):
                continue
            if any(all(edge(a,b) in E for a,b in combinations(X,2)) for X in combinations(S,3)):
                continue
            def triangle_free(W):
                return not any(all(edge(a,b) in E for a,b in combinations(X,2))
                               for X in combinations(W,3))
            assert any(triangle_free((S-D)|set(extras)) for D in deletions)
            assert all(len((S-D)|set(extras)) == len(S)+1 for D in deletions)
            cases += 1
    print("Checked all", cases, "valid local graphs for the three simultaneous swaps.")

if __name__ == "__main__":
    check_local_multi_swaps()

def check_five_contacts():
    from itertools import combinations, product
    ground = set(range(8))
    f = frozenset((0,1))
    clean_pool = [frozenset((2,3)),frozenset((4,5))]
    cases = 0
    for anchors in ((None,None),(None,0),(0,0),(0,1)):
        clean = [clean_pool[i] for i in sorted(set(a for a in anchors if a is not None))]
        base = [f]+clean
        def choices(anchor):
            fixed = f if anchor is None else f | clean_pool[anchor]
            for n_extra in range(6-len(fixed)):
                for extras in combinations(ground-fixed,n_extra):
                    C = fixed | frozenset(extras)
                    if all(not (e <= C) or e <= fixed for e in clean):
                        yield C
        for a,b in product(choices(anchors[0]), choices(anchors[1])):
            sets = [a,b]+clean
            deleted = {0}
            for i,e in enumerate(clean):
                target = set()
                for t in (a,b):
                    if not e <= t: target.update(e & t)
                assert len(target) <= 1
                deleted.add(next(iter(target or e)))
            adj = {(i,j) for i,j in combinations(range(len(sets)),2)
                   if not any(e <= sets[i] & sets[j] for e in base)}
            assert not any(all(edge in adj for edge in combinations(triple,2))
                           for triple in combinations(range(len(sets)),3))
            for i,j in adj:
                assert not (sets[i] & sets[j] - deleted)
            # An S-edge inside any one contact set was required to be in the
            # listed base. Other S-edges have no effect on a new triangle.
            assert all(e & deleted for e in base if any(e <= t for t in sets))
            assert len(sets) == len(deleted)+1
            cases += 1
    print("Checked all", cases, "padded contact configurations in the degree-five paired exchange.")


if __name__ == "__main__":
    check_five_contacts()
