"""Self-contained rooted-link check. Python 3 standard library only."""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def has_bad_rim(degree, edges):
    """Can a rim coloring rule out all 2**degree spoke colorings?"""
    forbidden = [
        [sum(1 << word for word in range(1 << degree)
             if (word >> x) & 1 == color and (word >> y) & 1 == color)
         for color in range(2)] for x, y in edges
    ]
    suffix = [0] * (len(edges) + 1)
    for i in range(len(edges) - 1, -1, -1):
        suffix[i] = suffix[i + 1] | forbidden[i][0] | forbidden[i][1]

    def kills_all(i, possible):
        if not possible:
            return True
        if possible & ~suffix[i]:
            return False
        return any(kills_all(i + 1, possible & ~forbidden[i][c])
                   for c in range(2 if i else 1))

    return kills_all(0, (1 << (1 << degree)) - 1)


def components(adjacency, skipped=None):
    color = {}
    group = {}
    for root in range(len(adjacency)):
        if root in color:
            continue
        color[root] = 0
        group[root] = root
        stack = [root]
        while stack:
            x = stack.pop()
            for y in adjacency[x]:
                if tuple(sorted((x, y))) == skipped:
                    continue
                if y not in color:
                    color[y] = 1 - color[x]
                    group[y] = root
                    stack.append(y)
                elif color[x] == color[y]:
                    return None, None
    return color, group


def two_page_restoration(adjacency, pages):
    colors, group = components(adjacency)
    if colors is None:
        return False
    possible_cuts = [group]
    for x, ns in enumerate(adjacency):
        for y in ns:
            if x < y:
                possible_cuts.append(components(adjacency, (x, y))[1])
    return all(colors[x] == colors[y] or any(g[x] != g[y] for g in possible_cuts)
               for x, y in combinations(range(pages), 2))


def rooted_links(degree, pages):
    """Number the pages, then private vertices, then the root vertex."""
    private = degree - 1 - pages
    pairs = list(combinations(range(private), 2))
    for mask in range(1 << len(pairs)):
        inner = [pair for i, pair in enumerate(pairs) if mask >> i & 1]
        if any(all(edge in inner for edge in combinations(triple, 2))
               for triple in combinations(range(private), 3)):
            continue
        types = [w for w in range(1, 1 << private)
                 if all(not (w >> x & w >> y & 1) for x, y in inner)]
        for labels in combinations_with_replacement(types, pages):
            edges = [(x + pages, y + pages) for x, y in inner]
            edges += [(i, pages + x) for i, w in enumerate(labels)
                      for x in range(private) if w >> x & 1]
            adjacency = [set() for _ in range(degree - 1)]
            for x, y in edges:
                adjacency[x].add(y)
                adjacency[y].add(x)
            link_degrees = [len(ns) + int(x < pages) for x, ns in enumerate(adjacency)] + [pages]
            if min(link_degrees) < 2:
                continue
            yield edges + [(i, degree - 1) for i in range(pages)], adjacency, link_degrees


def sharp_example():
    # 0,1 are the centers; 2..8 the pages; (9,10,11) and (12,13,14) the paths.
    paths = [(9, 10, 11), (12, 13, 14)]
    rims = {(9, 10): 0, (10, 11): 1, (12, 13): 0, (13, 14): 1}
    for s in range(2):
        x, y = paths[0][2 * s], paths[1][2 * s]
        for offset, pair in enumerate(((10, 13), (10, y), (x, 13))):
            for q in pair:
                rims[2 + 3 * s + offset, q] = 1 - s
        rims[8, x] = rims[8, y] = 1 - s
    spokes = {(u, p) for u in (0, 1) for p in list(range(2, 9)) + list(paths[u])}
    host = set(rims) | spokes | {(0, 1)}
    assert not any(all(e in host for e in combinations(K, 2)) for K in combinations(range(15), 4))
    assert not any(all(e in rims for e in combinations(K, 2)) for K in combinations(range(2, 15), 3))
    for spine in range(2):
        for word in range(64):
            bits = {q: (word >> (q - 9)) & 1 for q in range(9, 15)}
            if any(bits[x] == bits[y] == r for (x, y), r in rims.items() if x >= 9):
                continue
            def available(page, side, bit):
                return all((page, q) not in rims or (bit, bits[q]) != (rims[page, q],) * 2
                           for q in paths[side])
            assert any(not any((i, j) != (spine, spine) and
                               available(page, 0, i) and available(page, 1, j)
                               for i in range(2) for j in range(2)) for page in range(2, 9))
    print("Seven-page example: no extension for all 128 private-spoke and spine patterns.")


def check():
    for d in (8, 9):
        for t in range(4 if d == 8 else 5, d):
            tested = hard = 0
            for edges, adjacency, degrees in rooted_links(d, t):
                tested += 1
                if not has_bad_rim(d, edges):
                    continue
                hard += 1
                assert (d, t) in ((8, 4), (9, 5))
                assert two_page_restoration(adjacency, t)
                if d == 8:
                    assert max(degrees) == 4 and degrees.count(4) == 2
            print(f"degree={d} pages={t} tested={tested} hard={hard}")
    print("All hard ports have the two-page restoration property.")


if __name__ == "__main__":
    check()
    sharp_example()
