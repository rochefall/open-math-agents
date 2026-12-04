"""Exact path oracle and a family with arbitrarily thick intersecting books."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def key(x, y):
    return (min(x, y), max(x, y))


def extend(rims, first, last):
    predecessors = []
    choices = {first}
    for r in rims:
        parents = {y: x for x in choices for y in (0, 1) if (x, y) != (r, r)}
        predecessors.append(parents)
        choices = set(parents)
    if last not in choices:
        return None
    assigned = [last]
    for parents in reversed(predecessors):
        assigned.append(parents[assigned[-1]])
    return assigned[::-1]


def test_paths():
    checked = 0
    for length in range(1, 12):
        for rims in product((0, 1), repeat=length):
            for a, b in product((0, 1), repeat=2):
                signed = [a, *(r ^ (i % 2) for i, r in enumerate(rims)), b ^ ((length-1) % 2)]
                assignment = extend(rims, a, b)
                assert (assignment is not None) == (len(set(signed)) == 2)
                if assignment is not None:
                    assert assignment[0] == a and assignment[-1] == b
                    assert all(x != r or y != r for x, r, y in zip(assignment, rims, assignment[1:]))
                checked += 1
    return checked


def test_family(pages_per_pair):
    rng = Random(123456)
    adj = defaultdict(set)
    colors = {}
    shared_two_center_rims = set()
    projected = defaultdict(list)
    next_vertex = 4

    def fresh():
        nonlocal next_vertex
        vertex = next_vertex
        next_vertex += 1
        return vertex

    def put(x, y, color):
        assert x != y and colors.get(key(x, y), color) == color
        adj[x].add(y)
        adj[y].add(x)
        colors[key(x, y)] = color

    def octahedron_on(x, y, r):
        # K2,2,2 sharing just xy with the existing graph.
        a, b, s, t = (fresh() for _ in range(4))
        for u in (x, a):
            for v in (y, b):
                put(u, v, r)
            for v in (s, t):
                put(u, v, 1-r)
        for u in (y, b):
            for v in (s, t):
                put(u, v, rng.randrange(2))

    apex = [0, 0, 1, 1]
    for i, j in combinations(range(3), 2):
        put(i, j, int(i==0 and j==1))
    pages = [set() for _ in range(3)]
    for i, j in combinations(range(3), 2):
        for _ in range(pages_per_pair):
            p = fresh()
            pages[i].add(p)
            pages[j].add(p)
    hubs = [fresh() for _ in range(3)]
    for c, hub in enumerate(hubs):
        for p in sorted(pages[c]):
            # For each page make a 7-cycle through the private hub.
            for length in (3,4):
                path = [hub, *(fresh() for _ in range(length-1)), p]
                rims = [rng.randrange(2) for _ in range(length)]
                active = (c, 3) if c == 0 else (c,)
                if any(extend(rims, apex[z], apex[z]) is None for z in active):
                    # The only excluded rim words are alternating. A repeated
                    # adjacent bit ensures both endpoint choices are feasible.
                    rims[1] = rims[0]
                for z in active:
                    spokes = extend(rims, apex[z], apex[z])
                    assert spokes is not None
                    for x, val in zip(path, spokes):
                        put(z, x, val)
                    if length % 2:
                        for x, y in zip(path, path[1:]):
                            projected[key(x, y)].append(z)
                for x, y, val in zip(path, path[1:], rims):
                    put(x, y, val)
                    if c == 0:
                        shared_two_center_rims.add(key(x, y))
                    else:
                        octahedron_on(x, y, val)

    books = Counter({e: 0 for e in colors})
    triangles = 0
    for x in adj:
        for y in adj[x]:
            if y <= x:
                continue
            for z in adj[x] & adj[y]:
                if z <= y:
                    continue
                assert not (adj[x] & adj[y] & adj[z]), 'host has a K4'
                triple = key(x,y), key(y,z), key(x,z)
                assert len({colors[e] for e in triple}) == 2
                books.update(triple)
                triangles += 1
    assert min(books.values()) == 2
    assert all(books[i,j] == pages_per_pair+1 for i,j in combinations(range(3),2))
    heavy = {e for e in colors if books[e] > 3}
    expected = {key(i,j) for i,j in combinations(range(3),2)}
    expected |= {key(i,h) for i,h in enumerate(hubs)} | {key(3,hubs[0])}
    assert heavy == expected
    assert all(books[r] == 2 for r in shared_two_center_rims)
    overlaps = [r for r, centers in projected.items() if len(centers) > 1]
    assert len(overlaps) == 6 * pages_per_pair
    assert max(books.values()) == 4 * pages_per_pair
    return len(adj), len(colors), triangles, len(heavy), len(overlaps), Counter(books.values())


if __name__ == '__main__':
    print('path assignments verified', test_paths())
    for r in (3, 13, 30):
        n, m, t, h, both, hist = test_family(r)
        print(f'{r} pages per center pair; n={n}, m={m}, triangles={t}, heavy={h}, dual-clause rims={both}, books={dict(sorted(hist.items()))}')
