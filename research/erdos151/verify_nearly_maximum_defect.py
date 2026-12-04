"""Exhaust the four-contact inequality and its consequences on small graphs."""
from itertools import combinations


def check(n):
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    counts = [bin(mask).count("1") for mask in range(full+1)]
    cases = hosts = saturated = 0
    for word in range(1 << len(edges)):
        adj = [0] * n
        for i, (s, t) in enumerate(edges):
            if word >> i & 1:
                adj[s] |= 1 << t
                adj[t] |= 1 << s
        oldedges = [(s, t) for s, t in edges if adj[s] >> t & 1]
        def has_edge(mask):
            return any(mask >> s & 1 and mask & adj[s] for s in range(n))
        if any(has_edge(adj[s] & adj[t]) for s, t in oldedges):
            continue
        hosts += 1
        ts = [(1 << s) | (1 << t) | (1 << u) for s,t,u in combinations(range(n), 3)
              if adj[s] >> t & adj[s] >> u & adj[t] >> u & 1]
        tfs = [mask for mask in range(full + 1) if all(mask & b != b for b in ts)]
        m = max(counts[mask] for mask in tfs)
        for mask in tfs:
            d = counts[mask]
            # Maximizing 4O−T over every subfamily amounts to keeping
            # every strictly positive summand.
            largest = sum(max(0, 4 - counts[adj[s] & mask])
                          for s in range(n) if not mask >> s & 1 and has_edge(adj[s] & mask))
            assert largest <= d * (m - d + 1)
            cases += 1
        if any(not (adj[s] >> t & 1) and not has_edge(adj[s] & adj[t]) for s,t in edges):
            continue
        saturated += 1
        assert (m+4)*len(oldedges) >= 2*n*(n-1) + 3*len(ts)
        for s in range(n):
            d = counts[adj[s]]
            e = sum(bool(adj[s] >> t & adj[s] >> u & 1) for t,u in oldedges)
            x = sum(m-counts[adj[t]] for t in range(n) if adj[s] >> t & 1)
            assert 2*e + x + (m-d)**2 <= m*m - 4*(n-d-1)
    return hosts, saturated, cases


if __name__ == '__main__':
    for order in range(1, 7):
        print(order, *check(order), flush=True)


def check_marked(n):
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    card = [bin(mask).count('1') for mask in range(full+1)]
    markings = maximal = cases = 0
    for word in range(1 << len(edges)):
        adj = [0]*n
        old = [(a,b) for i,(a,b) in enumerate(edges) if word >> i & 1]
        for a,b in old:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        def edge_count(mask):
            return sum(mask >> a & mask >> b & 1 for a,b in old)
        if any(edge_count(adj[a] & adj[b]) for a,b in old):
            continue
        tris = [(1 << a) | (1 << b) | (1 << c) for a,b,c in combinations(range(n),3)
                if adj[a] >> b & adj[a] >> c & adj[b] >> c & 1]
        oldsets = [mask for mask in range(full+1) if all(mask & t != t for t in tris)]
        bare = [(a,b) for a,b in old if not (adj[a] & adj[b])]
        for sel in range(1 << len(bare)):
            f = [(a,b) for i,(a,b) in enumerate(bare) if sel >> i & 1]
            rows = [mask for mask in oldsets if all(not(mask >> a & mask >> b & 1)
                                                     for a,b in f)]
            m = max(card[mask] for mask in rows)
            if len(f) == len(bare):
                assert n * (4*n - (m+2)**2) <= 12*(m-1)*len(f)
            marks = [0]*n
            for a,b in f:
                marks[a] |= 1 << b
                marks[b] |= 1 << a
            markings += 1
            for mask in rows:
                d, largest = card[mask], 0
                closed = [0] * n
                ordinary = [0] * n
                cheap = [0] * n
                for w in range(n):
                    if mask >> w & 1:
                        continue
                    contact = adj[w] & mask
                    marked = marks[w] & contact
                    if card[contact] <= 2 and card[marked] == 1:
                        cheap[marked.bit_length() - 1] += 1
                    blockers = edge_count(contact)
                    if not blockers:
                        continue
                    # No marked edge from w to either endpoint of a blocker
                    # is possible, since it would belong to a triangle.
                    bad = card[contact]==3 and blockers==1 and bool(marks[w] & contact)
                    largest += max(0,4-card[contact]-int(bad))
                    if marked or card[contact] >= 4:
                        continue
                    for s in range(n):
                        if not (contact >> s & 1):
                            continue
                        degree = card[contact & adj[s]]
                        if card[contact] == 2 or degree == 2:
                            closed[s] += 1
                        elif blockers == 1 and degree == 1:
                            ordinary[s] += 1
                assert largest <= d*(m-d+1)
                assert all(2*(c+g)+q <= 2*(m-d+1)
                           for c,g,q in zip(closed,cheap,ordinary))
                cases += 1
            if any(not (adj[a] >> b & 1) and not edge_count(adj[a]&adj[b])
                   and not (marks[a] & adj[b] or marks[b] & adj[a]) for a,b in edges):
                continue
            maximal += 1
            paths = sum(card[adj[a]]+card[adj[b]]-2 for a,b in f)
            assert (m+4)*len(old)+3*paths >= 2*n*(n-1)+3*len(tris)
    return markings, maximal, cases


if __name__ == '__main__':
    for order in range(1,6):
        print('marked', order, *check_marked(order), flush=True)
