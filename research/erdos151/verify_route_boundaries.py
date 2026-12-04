"""Independent finite certificates for the mixed-clause spine extension."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def edge(a, b):
    return tuple(sorted((a, b)))


def ring(vertices):
    return {edge(a, b) for a, b in zip(vertices, vertices[1:] + vertices[:1])}


def cut_boundary():
    first = list(range(12))
    second = [0, 2, 8, 3, 5, 7, 9, 1, 10, 6, 11, 4]
    rings = ring(first) | ring(second)
    assert len(rings) == 24
    triangles = [
        {edge(a, b), edge(b, c), edge(a, c)}
        for a, b, c in combinations(first, 3)
        if {edge(a, b), edge(b, c), edge(a, c)} <= rings
    ]
    assert len(triangles) == 8
    assert set.union(*triangles) == rings
    assert all(len(a & b) == 0 for a, b in combinations(triangles, 2))
    cuts = [sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in rings)
            for mask in range(1 << 11)]
    assert max(cuts) == 16
    # Each cut crosses at most two edges of each disjoint triangle.
    print(f"Twelve pages: 24 cyclic adjacencies, max cut {max(cuts)}, "
          f"minimum same-side adjacencies {24 - max(cuts)}.")


def path_masks(order, mask):
    base = lambda i: (mask >> i) & 1
    # Use two or three edges according to whether the prescribed end
    # bits agree. Color each rim by the earlier bipartition bit.
    marks = [0]
    unrolled = [base(order[0])]
    for i, j in zip(order, order[1:]):
        for _ in range(2 if base(i) == base(j) else 3):
            unrolled.append(1 - unrolled[-1])
        marks.append(len(unrolled) - 1)
    masks = set()
    for spokes in product(range(2), repeat=len(unrolled)):
        if any(x == y == z for x, y, z in zip(spokes, spokes[1:], unrolled)):
            continue
        masks.add(sum(spokes[k] << j for k, j in zip(marks, order)))
    return masks


def fixed_exterior_boundary():
    first = path_masks(range(6), 25)
    second = path_masks([0, 2, 4, 1, 3, 5], 11)
    assert first == {25, 24, 26, 30, 22, 6, 38}
    assert second == {11, 10, 14, 30, 28, 20, 52}
    assert all(a & b and (a | b) != 63 for a, b in product(first, second))
    print("Six pages: all 49 possible pairs of page masks obstruct the fixed exterior.")


def mixed_split(old, ordinary, base, rng):
    old = [tuple(row) for row in old]
    ordinary = [dict(row) for row in ordinary]
    assert all(len({base[x] for x in row}) > 1 for row in old)
    rows = [list(row) for row in old + ordinary]
    for row in rows:
        rng.shuffle(row)
    row_ids = list(range(len(rows)))
    rng.shuffle(row_ids)
    owner = {}

    def augment(i, seen):
        for x in rows[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or augment(owner[x], seen):
                owner[x] = i
                return True
        return False

    assert all(augment(i, set()) for i in row_ids)
    representative = {i: x for x, i in owner.items()}
    value = {x: b for x, b in base.items() if x not in owner}
    for j, row in enumerate(ordinary, len(old)):
        x = representative[j]
        value[x] = row[x]
    predecessors = defaultdict(list)
    for i, row in enumerate(old):
        x = representative[i]
        for y in row:
            if y != x:
                predecessors[y].append(x)
    queue = deque(value)
    while queue:
        y = queue.popleft()
        for x in predecessors[y]:
            if x not in value:
                value[x] = 1 - value[y]
                queue.append(x)
    for x, b in base.items():
        value.setdefault(x, b)
    assert all(len({value[x] for x in row}) > 1 for row in old)
    assert all(any(value[x] == want for x, want in row.items()) for row in ordinary)
    return value


def chain_walk(path, rims, start, end):
    saved = [{start: None}]
    for a, b in zip(path, path[1:]):
        bits = {}
        for old in saved[-1]:
            for new in (0, 1):
                if old != new or old != rims[edge(a, b)]:
                    bits[new] = old
        saved.append(bits)
    assert end in saved[-1]
    result = [end]
    for layer in reversed(saved[1:]):
        result.append(layer[result[-1]])
    return dict(zip(path, reversed(result)))


def branch_fixture(n=12):
    assert n % 2 == 0 and n >= 10
    P = [f"P{i}" for i in range(n)]
    A = [f"A{i}" for i in range(n)]
    B = [f"B{i}" for i in range(n)]
    X = [f"X{i}" for i in range(n)]
    Y = [f"Y{i}" for i in range(n)]
    chains = []
    def chain(left, right, length):
        prefix = f"i{len(chains)}."
        chains.append([left] + [prefix + str(k) for k in range(1, length)] + [right])
    ends = {p: 0 for p in P}
    for i in range(n):
        ends[A[i]] = ends[B[i]] = i % 2
        for vertices in (A, B):
            chain(vertices[i], vertices[(i + 1) % n], 1)
        chain(A[i], P[i], 3 if i % 3 == 0 else 2 - i % 2)
        chain(B[i], P[i], 3 + i % 2)
    left = {edge(a, b) for path in chains for a, b in zip(path, path[1:])}
    right = set()
    for i in range(n):
        for a,b in [(X[i], P[i]), (X[(i + 1) % n], P[i]),
                    (X[i], Y[i]), (Y[i], Y[(i + 2) % n])]:
            right.add(edge(a,b))
    vertices = lambda edges: {x for e in edges for x in e}
    lv, rv = vertices(left), vertices(right)
    assert lv & rv == set(P)
    rims = left | right
    edges = rims | {edge("u", "v")}
    edges |= {edge("u", x) for x in lv} | {edge("v", x) for x in rv}
    edges |= {edge(h, x) for h in ("h1", "h2") for x in lv}
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    triangles = {tuple(sorted((x, y, z))) for x, y in edges for z in adj[x] & adj[y]}
    assert not any(adj[x] & adj[y] & adj[z] for x, y, z in triangles)
    assert adj["u"] & adj["v"] == set(P)
    row_edges = lambda t: tuple(edge(a, b) for a, b in combinations(t, 2))
    all_rows = [row_edges(t) for t in sorted(triangles)]
    degree = Counter(x for row in all_rows for x in row)
    assert degree[edge("u","v")] == n
    assert all(d <= 3 for e, d in degree.items() if e != edge("u","v"))
    assert all(degree[e] == 3 for e in left)
    assert max(sum(x in e for e in left) for x in lv) == 3
    assert max(sum(x in e for e in right) for x in rv) == 3
    old = [row_edges(t) for t in sorted(triangles) if "u" not in t]
    base = {e: int(e in rims) for e in edges if "u" not in e}
    ordinary = []
    for path in chains:
        a, b = ends[path[0]], ends[path[-1]]
        length = len(path) - 1
        if a ^ b == length % 2:
            continue
        assert length >= 3
        prefix = [edge(x, y) for x, y in zip(path[:3], path[1:4])]
        ordinary.append(dict(zip(prefix, (1-a, a, 1-a))))
    capacity = Counter(x for row in old + ordinary for x in row)
    assert max(capacity.values()) <= 3
    color_tallies = set()
    for trial in range(16):
        value = mixed_split(old, ordinary, base, Random(trial))
        value[edge("u","v")] = 1
        for path in chains:
            bits = chain_walk(path, value, ends[path[0]], ends[path[-1]])
            for x, color in bits.items():
                assert value.setdefault(edge("u", x), color) == color
        assert set(value) == edges
        assert all(len({value[x] for x in row}) == 2 for row in all_rows)
        color_tallies.add(sum(value.values()))
    print(f"{n}-page branching fixture: {len(adj)} vertices, {len(edges)} edges, "
          f"{len(all_rows)} triangles, {len(ordinary)} signed OR rows, "
          f"16 checked full colorings ({len(color_tallies)} distinct color tallies).")


if __name__ == "__main__":
    cut_boundary()
    fixed_exterior_boundary()
    branch_fixture()
    branch_fixture(26)
