"""Exhaust the directed-pair exchange rules and replay the scalar bound."""
from itertools import combinations


def verify_local(n=6):
    vertices = range(n)
    pairs = list(combinations(vertices, 2))
    full = (1 << n) - 1
    shapes = {}
    checked_graphs = checked_pairs = checked_substitutes = 0
    for word in range(1 << len(pairs)):
        adj = [0] * n
        for i, (u, v) in enumerate(pairs):
            if word >> i & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if any(adj[u] >> v & 1 and adj[u] & adj[v] for u, v in pairs):
            continue
        checked_graphs += 1
        edges = [(1 << u) | (1 << v) for u, v in pairs if adj[u] >> v & 1]
        blockers = [[edge for edge in edges if edge & mask == edge] for mask in range(full+1)]
        rows = {}
        for four in combinations(vertices, 4):
            mask = sum(1 << u for u in four)
            deg = tuple(sorted(bin(adj[u] & mask).count('1') for u in four))
            if deg not in ((1, 1, 1, 1), (1, 1, 2, 2), (2, 2, 2, 2)):
                continue
            admitted = []
            nonoriented = set()
            for s in four:
                for t in four:
                    if t == s or adj[s] >> t & 1:
                        continue
                    deleted = (1 << s) | (1 << t)
                    remaining = mask & ~deleted
                    if blockers[remaining] or remaining & ~(adj[s] | adj[t]):
                        continue
                    nonoriented.add(tuple(sorted((s, t))))
                    if deg != (1, 1, 1, 1) and remaining & ~adj[s]:
                        continue
                    admitted.append((s, t))
                    rows.setdefault((s, t), []).append((mask, deg))
            expected = {(1, 1, 1, 1): (8, 4), (1, 1, 2, 2): (2, 2), (2, 2, 2, 2): (4, 2)}
            assert (len(admitted), len(nonoriented)) == expected[deg]
            shapes[deg] = shapes.get(deg, 0) + 1
        for (s, t), rows_st in rows.items():
            root = 1 << s
            survivors = full ^ (root | (1 << t))
            # Includes two distinct outside vertices with identical old contacts.
            for w, _ in rows_st:
                for other, _ in rows_st:
                    shared = w & other
                    # If there could be an old vertex in a mixed triangle,
                    # the new edge is forbidden because of this old edge.
                    assert not (shared & survivors) or blockers[shared]
                    checked_pairs += 1
            for y, by in enumerate(blockers):
                if not (y & root) or not by or any(not e & root for e in by):
                    continue
                remote = y & ~(root | adj[s])
                assert not blockers[remote]
                assert not blockers[y & survivors]
                for w, deg in rows_st:
                    if w & remote & survivors:
                        # Only a 2K2 can lose a directed admission. At (s,z)
                        # where z is this remote, it is safe unconditionally.
                        assert deg == (1, 1, 1, 1)
                        bad = w & remote
                        assert bad and not (bad & (bad - 1))
                        assert not blockers[w & ~(root | bad)]
                        assert not (w & remote & ~(root | bad))
                    else:
                        common = w & y
                        assert not (common & survivors) or blockers[common]
                    checked_substitutes += 1
    return checked_graphs, shapes, checked_pairs, checked_substitutes


def scalar(m, outside, e, K):
    assert m >= 18 and K >= 0
    numerator = 20*outside - m*(m+7) + 2*e - (m+26)*K
    return (numerator+5)//6


def basic_scalar(m, outside, e, K):
    assert m >= 18 and K >= 0
    numerator = 20*outside - m*(m+14) + 2*e - (8+max(m-24,0))*K
    return (numerator+5)//6


def zero_slack(m, outside, e):
    return 4*outside - 2*m - (m*(m-1)//2-e)//2


def check_promotion():
    checked = 0
    for m in range(18, 36):
        for H in range(9):
            for h in range(H+1):
                for k in range(H-h+1):
                    # After allowing up to 2(H-h-k) extra P3 sites, the
                    # uneliminated term is bounded below by -(m-1)H.
                    assert -17*H + (18-m)*h + 15*k >= -(m-1)*H
                    checked += 1
    return checked


if __name__ == '__main__':
    sums = verify_local()
    print('Six-vertex triangle-free old masks, admitted shapes, pair and substitute tests:', sums)
    assert sums == (5789, {(1,1,1,1):5850,(1,1,2,2):18900,(2,2,2,2):3780}, 192060, 956700)
    assert check_promotion() == 2970
    for n, m in ((181, 27), (194, 28), (195, 28)):
        outside = n-m-1
        maximum = m*m-4*outside
        assert maximum >= 5
        values = [scalar(m, outside, (maximum-K)//2, K) for K in range(6)]
        print('order', n, 'scalar J at nearest integral e for K=0..5', values,
              'K=0 refinement', zero_slack(m, outside, maximum//2))
    assert [basic_scalar(27,153,(117-k)//2,k) for k in range(6)] == [345,343,341,339,337,335]
    assert zero_slack(27,153,58) == 412
