"""Verify the local deletion in every labeled triangle-free old graph on six vertices.

Also replay the aggregate with only integer parameters, independently of
the optional run-shape refinements in general_demand.py.
"""
from itertools import combinations, product


def check_local(n=6):
    pairs = list(combinations(range(n), 2))
    vertices = range(n)
    full = (1 << n) - 1
    records = [0] * 5
    for word in range(1 << len(pairs)):
        adj = [0] * n
        for i, (u, v) in enumerate(pairs):
            if word >> i & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if any(adj[u] >> v & 1 and adj[u] & adj[v] for u, v in pairs):
            continue
        records[0] += 1
        edges = [((1 << u) | (1 << v)) for u, v in pairs if adj[u] >> v & 1]
        blockers = [[edge for edge in edges if edge & mask == edge] for mask in range(full+1)]
        for s in vertices:
            root = 1 << s
            regular = [mask for mask, b in enumerate(blockers)
                       if mask & root and len(b) == 2 and bin(mask).count("1") == 4
                       and not (b[0] & b[1])]
            substitutes = [mask for mask, b in enumerate(blockers)
                           if mask & root and b and all(edge & root for edge in b)]
            # A new-new edge is locally allowed precisely when its old
            # common neighbors contain no edge (which would make a K4).
            for t in vertices:
                opposite = 1 << t
                if t == s or root & adj[t]:
                    continue
                sites = [mask for mask in regular if mask & opposite]
                if not sites:
                    continue
                deleted = root | opposite
                survivors = full ^ deleted
                for w, other in product(sites, repeat=2):
                    records[1] += 1
                    common = w & other
                    assert not (common & survivors) or blockers[common]
                    for y in substitutes:
                        remote = y & ~(root | adj[s])
                        assert not blockers[remote]
                        if remote & survivors & (w | other):
                            continue
                        records[2] += 1
                        for mask in (w, other):
                            assert not (mask & y & survivors) or blockers[mask & y]
                        # Each individual outside page has no surviving old blocker.
                        assert all(not blockers[mask & survivors] for mask in (w, other, y))
                for y, other_y in combinations(substitutes, 2):
                    # A legitimate pair must be adjacent, so their shared old
                    # contact after s-deletion is necessarily a remote of both.
                    shared = y & other_y
                    if blockers[shared] or not (shared & ~root):
                        continue
                    far = y & ~(root | adj[s])
                    other_far = other_y & ~(root | adj[s])
                    records[3] += 1
                    assert far & other_far
                    for w in sites:
                        if w & far or w & other_far:
                            continue
                        records[4] += 1
                        assert not (w & y & survivors) or blockers[w & y]
                        assert not (w & other_y & survivors) or blockers[w & other_y]
    return records


def lower_J(m, outside, e, x):
    K = m*m-x-2*e-4*outside
    assert m >= 18 and K >= 0
    best = None
    for j in range(K+1):
        for w in range(j+1):
            H = j-w
            for X in range(K-j+1):
                for p in range(m//2+1):
                    for b in range(m-2*p-j+1):
                        r = m-2*p-j-b
                        if X > b or w > b or b and not (w or H or X):
                            continue
                        if b > 4*X+3*w+5*H:
                            continue
                        # These are the general component bounds. The objective
                        # needs only the total number of unique pages and (4).
                        U = p+b
                        t_cap = 2*j
                        need = ((m-4)*p-4*r+(m-8)*b-(m-4)*w - 2*e-2*x
                                - 10*(K-j)+2*X-min(8*t_cap, 6*H))
                        E = max(0, (need+7)//8)
                        pairs = (4*(outside-U-r-K+j-2*w)
                                 - m*(m-1)//2 + e - H*(2*m-H-1)//2-2*(b+w))
                        if m-H >= 10:
                            E=max(E,(pairs+3)//4)
                        doubled=min(-h*(2*m-h-1)//2+h*(b-w)-6*(H-h)
                                    +min(0,h-3)*(2*w+H-h) for h in range(H+1))
                        pairs2=4*(outside-U-r-K+j)-m*(m-1)//2+e-b-3*w+doubled
                        E=max(E,(pairs2+3)//4)
                        mixed=8*(outside-U-r-K+j-2*w)-m*(m-1)+2*e-(m-1)*H-b-w+6*X
                        E=max(E,(mixed+5)//6)
                        J = 2*outside-U+E
                        if best is None or J < best:
                            best = J
    return best


if __name__ == '__main__':
    counts = check_local()
    assert counts == [5789, 71280, 448920, 67680, 6480]
    print('Triangle-free old graphs and local cases:', counts)
    values = []
    for K in range(6):
        e = (117-K)//2
        values.append(lower_J(27, 153, e, 117-K-2*e))
    print('Shape-independent component relaxation at nearest integral e:', values)
