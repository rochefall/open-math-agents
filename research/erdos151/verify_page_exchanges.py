"""Exhaustive small-graph verification of page swaps and the neighborhood Hall bound."""
from itertools import combinations


count_bits = getattr(int, "bit_count", lambda value: bin(value).count("1"))


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def structure(adj):
    forbidden = []
    bare = 0
    for x, nbrs in enumerate(adj):
        for y in members(nbrs):
            if x >= y:
                continue
            common = nbrs & adj[y]
            xy = 1 << x | 1 << y
            if not common:
                forbidden.append(xy)
                bare |= xy
            for z in members(common):
                if z <= y:
                    continue
                if adj[z] & common:
                    return None
                forbidden.append(xy | 1 << z)
    return forbidden, bare


def census(n):
    vertices = (1 << n) - 1
    pairs = list(combinations(range(n), 2))
    count = [0, 0, 0, 0]
    for encoding in range(1 << len(pairs)):
        adj = [0] * n
        for j in members(encoding):
            x, y = pairs[j]
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        data = structure(adj)
        if data is None:
            continue
        forbidden, touches_bare = data
        free = [all(a & S != a for a in forbidden) for S in range(1 << n)]
        m = max(count_bits(S) for S in range(1 << n) if free[S])
        min_edges = min(sum(count_bits(S & adj[s]) for s in members(S)) // 2
                        for S in range(1 << n) if free[S] and count_bits(S) == m)
        count[0] += 1
        for S in range(1 << n):
            if not free[S] or count_bits(S) != m:
                continue
            count[1] += 1
            outside = vertices ^ S
            consumed = 0
            clean = 0
            delta = max(map(count_bits, adj), default=0)
            induced = sum(count_bits((S & adj[s])) for s in members(S)) // 2
            for t in members(outside):
                contacts = adj[t] & S
                if count_bits(contacts) == 2:
                    a, b = members(contacts)
                    if not (adj[a] >> b) & 1:
                        continue
                    clean += 1
                    if induced == min_edges:
                        assert all(count_bits(S & adj[x]) == 1 for x in (a,b))
                elif count_bits(contacts) == 1:
                    a = next(members(contacts))
                    assert not (adj[a] & adj[t])
                    if induced == min_edges:
                        assert not adj[a] & S
                else:
                    continue
                assert not (consumed & contacts)
                consumed |= contacts
            bare_ends = [t for t in members(outside) if any(
                not (adj[t] & adj[a]) for a in members(adj[t] & S)
            )]
            if not bare_ends:
                assert 3 * (n - m) <= m * delta - 2 * induced + clean
            assert clean <= induced
            unique = set()
            centers = set()
            for t in members(outside):
                contact = adj[t] & S
                if count_bits(contact) > 3 or t in bare_ends:
                    continue
                rows = [(a,b) for a,b in combinations(members(contact), 2)
                        if adj[a] & (1 << b)]
                if len(rows) == 1:
                    assert rows[0] not in unique
                    unique.add(rows[0])
                else:
                    assert len(rows) == 2
                    c, = set(rows[0]) & set(rows[1])
                    assert c not in centers
                    assert not (consumed & (1 << c))
                    centers.add(c)
            assert len(centers) <= induced - clean
            correction = sum(4 - count_bits(S & adj[t]) for t in bare_ends)
            assert 4 * (n - m) <= m * delta + correction
            for s in members(S):
                rest = S ^ (1 << s)
                swappable = [t for t in members(outside) if free[rest | (1 << t)]]
                assert len(swappable) <= 2
                assert all(adj[t] & (1 << s) for t in swappable)
                if len(swappable) == 2:
                    x, y = swappable
                    assert adj[x] & (1 << y)
                    assert adj[x] & adj[y] & rest & ~adj[s]
            for v in range(n):
                bit = 1 << v
                open_neighborhood = adj[v]
                far = S & ~(open_neighborhood | bit)
                for A in subsets(open_neighborhood & outside):
                    B = 0
                    for x in members(A):
                        B |= adj[x] & far
                    result = (S & ~(B | bit)) | A
                    assert free[result]
                    assert count_bits(A) <= count_bits(B) + bool(S & bit)
                    count[2] += 1
                    count[3] += int(bool(A) and
                                    count_bits(A) == count_bits(B) + bool(S & bit))
    return count


def extension_certificate(n):
    pairs = list(combinations(range(n), 2))
    cases = 0
    partial_selections = 0
    for mask in range(1 << len(pairs)):
        H = [0] * n
        for j in members(mask):
            a,b = pairs[j]
            H[a] |= 1 << b
            H[b] |= 1 << a
        host_data = structure(H)
        if host_data is None:
            continue
        old_forbidden, _ = host_data
        G = H[:] + [0] * (2*n)
        for t in range(n):
            a, b = n+2*t, n+2*t+1
            for i,j in ((a,b),(t,a),(t,b)):
                G[i] |= 1 << j
                G[j] |= 1 << i
        new_forbidden, _ = structure(G)
        for X in range(1 << n):
            private = sum(3 << (n+2*t) for t in range(n))
            for t in members(X):
                private ^= 1 << (n+2*t)
            Sswap = private | X
            assert count_bits(Sswap) == 2*n
            assert all(Sswap & row != row for row in new_forbidden) == all(
                X & row != row for row in old_forbidden
            )
            partial_selections += 1
        cases += 1
    return cases, partial_selections


if __name__ == "__main__":
    totals = [0, 0, 0, 0]
    for n in range(1, 7):
        checks = census(n)
        print("order", n, "K4-free labeled graphs, max free sets, exchanges, "
              "nonempty tight exchanges:", *checks, flush=True)
        totals = list(map(sum, zip(totals, checks)))
    print("totals:", *totals)
    print("pendant-triangle realization at order 5: graphs, swaps:", *extension_certificate(5))
