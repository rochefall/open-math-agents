"""Independent finite checks for the bounded-book proof. Python 3, standard library."""
from collections import Counter
from itertools import combinations


def triangle_system(edges):
    points = sorted(tuple(sorted(e)) for e in edges)
    index = {edge: i for i, edge in enumerate(points)}
    vertices = sorted(set(v for e in points for v in e))
    lines = []
    for triangle in combinations(vertices, 3):
        sides = list(combinations(triangle, 2))
        if all(side in index for side in sides):
            lines.append(tuple(index[side] for side in sides))
    return points, lines


def incidence(n, lines):
    incident = [set() for _ in range(n)]
    adjacent = [set() for _ in range(n)]
    for i, line in enumerate(lines):
        assert len(line) == len(set(line)) == 3
        for x in line:
            incident[x].add(i)
            adjacent[x].update(y for y in line if y != x)
    return incident, adjacent


def thin(adjacent):
    return all(len(row & adjacent[y]) == 1
               for x, row in enumerate(adjacent) for y in row if x < y)


def coloring(n, lines, prescribed=()):
    """Solve the two not-all-equal clauses per triangle by unit propagation."""
    clauses = [tuple(sign * (x + 1) for x in line)
               for line in lines for sign in (1, -1)]

    clauses.extend((i + 1 if bit else -(i + 1),) for i, bit in prescribed)

    def solve(remaining, assigned):
        if not remaining:
            return assigned
        clause = min(remaining, key=len)
        if not clause:
            return None
        lit = clause[0]
        for choice in ([lit] if len(clause) == 1 else [lit, -lit]):
            new = [tuple(l for l in row if l != -choice)
                   for row in remaining if choice not in row]
            answer = solve(new, assigned | {choice})
            if answer is not None:
                return answer
        return None

    result = solve(clauses, set())
    assert result is not None
    answer = [x+1 in result for x in range(n)]
    assert all(answer[i] == bit for i, bit in prescribed)
    assert all(len({answer[x] for x in row}) == 2 for row in lines)
    return answer


def check_comparison(n, points, lines, colors):
    incident, _ = incidence(len(points), lines)
    red = {edge for i, edge in enumerate(points) if colors[i] or not incident[i]}
    _, red_triangles = triangle_system(red)
    assert not red_triangles
    bare = {edge for i, edge in enumerate(points) if not incident[i]}
    for mask in range(1 << n):
        def inside(edge):
            return all(mask & (1 << x) for x in edge)
        if not any(inside(edge) for edge in red):
            assert not any(inside(edge) for edge in bare)
            assert not any(all(inside(points[i]) for i in line) for line in lines)


def complete(n, lines, colors):
    start = n
    for _ in range(3):
        incident, adjacent = incidence(n, lines)
        assert thin(adjacent)
        assert all(len(adjacent[i]) == 2*len(incident[i]) for i in range(n))
        if all(len(row) == 3 for row in incident):
            break
        new_lines = [tuple(j*n + x for x in line) for j in range(3) for line in lines]
        for i, row in enumerate(incident):
            if len(row) < 3:
                new_lines.append((i, i+n, i+2*n))
        new_colors = colors + [not x for x in colors] + colors
        assert all(len({new_colors[x] for x in row}) == 2 for row in new_lines)
        lines, colors, n = new_lines, new_colors, 3*n
    incident, adjacent = incidence(n, lines)
    assert all(len(row) == 3 for row in incident) and thin(adjacent)
    assert all(len(row) == 6 for row in adjacent)
    return start, n, len(lines)


def block_max_degree(n, lines):
    """Tarjan edge blocks of the bipartite incidence graph, including bridges."""
    adj = [[] for _ in range(n + len(lines))]
    for i, line in enumerate(lines, start=n):
        for p in line:
            adj[p].append(i)
            adj[i].append(p)
    time = 0
    seen, low, stack, maxima = {}, {}, [], []

    def visit(v, parent):
        nonlocal time
        time += 1
        seen[v] = low[v] = time
        for w in adj[v]:
            if w not in seen:
                stack.append((v, w))
                visit(w, v)
                low[v] = min(low[v], low[w])
                if low[w] >= seen[v]:
                    counts = Counter()
                    while True:
                        edge = stack.pop()
                        counts.update(x for x in edge if x < n)
                        if edge == (v, w):
                            break
                    maxima.append(max(counts.values()))
            elif w != parent and seen[w] < seen[v]:
                stack.append((v, w))
                low[v] = min(low[v], seen[w])

    for v in range(len(adj)):
        if v not in seen:
            visit(v, -1)
    return max(maxima, default=0)


def terminal_fixture(n, lines, x, y):
    """Six copies in three arms, glued exactly as in the two-terminal proof."""
    next_point = 1  # point 0 is the common hub
    all_lines, tips = [], []
    for _ in range(3):
        root = 0
        for _ in range(2):
            point = []
            for v in range(n):
                if v == x:
                    point.append(root)
                else:
                    point.append(next_point)
                    next_point += 1
            all_lines.extend(tuple(point[i] for i in line) for line in lines)
            root = point[y]
        tips.append(root)
    all_lines.append(tuple(tips))
    rows, graph = incidence(next_point, all_lines)
    assert max(map(len, rows)) <= 3 and thin(graph)
    coloring(next_point, all_lines)
    return next_point, len(all_lines)


def tripartite(parts):
    return {tuple(sorted((x, y))) for a, b in combinations(parts, 2) for x in a for y in b}


def main():
    six = 6
    all_edges = list(combinations(range(six), 2))
    cliques = [set(combinations(q, 2)) for q in combinations(range(six), 4)]
    totals = Counter()
    for mask in range(1 << len(all_edges)):
        edges = {e for j, e in enumerate(all_edges) if mask & (1 << j)}
        points, lines = triangle_system(edges)
        rows, graph = incidence(len(points), lines)
        k4free = not any(q <= edges for q in cliques)
        assert thin(graph) == k4free
        if not k4free:
            continue
        totals['K4-free'] += 1
        if max(map(len, rows), default=0) > 3:
            totals['four-page book'] += 1
            continue
        assert all(len(graph[i]) == 2*len(row) for i, row in enumerate(rows))
        check_comparison(six, points, lines, coloring(len(points), lines))
        for x, y in combinations(range(len(points)), 2):
            if rows[x] and rows[y] and len(rows[x]) + len(rows[y]) <= 3:
                coloring(len(points), lines, [(x, False), (y, True)])
                coloring(len(points), lines, [(x, False), (y, False)])
                totals['terminal pairs with both parities'] += 1
        totals['bounded-book comparisons'] += 1
    assert totals['terminal pairs with both parities'] == 292800
    assert totals['K4-free'] == 27626
    assert totals['bounded-book comparisons'] + totals['four-page book'] == totals['K4-free']
    print('All 32,768 labeled graphs on six vertices:', dict(totals))
    a = tripartite([[0, 2, 3], [1, 4, 5], [6, 7, 8]])
    b = tripartite([[0, 9, 10], [1, 11, 12], [13, 14, 15]])
    path = [0, 1, 20, 21, 22, 23, 2, 4]
    strip = {tuple(sorted(e)) for t in range(len(path)-2)
             for e in combinations(path[t:t+3], 2)}
    assert strip & a == {(0, 1), (2, 4)}
    assert len(triangle_system(strip | a)[1]) == len(triangle_system(strip)[1]) + len(triangle_system(a)[1])
    base_points, base_lines = triangle_system(a)
    strip_points, strip_lines = triangle_system(strip)
    base_colors = coloring(len(base_points), base_lines)
    common = [(strip_points.index(e), base_colors[base_points.index(e)]) for e in sorted(strip & a)]
    coloring(len(strip_points), strip_lines, common)
    print('six-copy equalizing construction (points, lines):',
          terminal_fixture(5, [(0,1,2),(2,3,4)], 0, 2))
    fixtures = [
        ('triangle plus bare edge', {(0,1),(0,2),(1,2),(2,3)}, 1, 1),
        ('K(3,3,3)', a, 3, 3),
        ('two K(3,3,3) sharing an edge', a | b, 6, 3),
        ('K(3,3,3) plus a strip glued along two edges', a | strip, 4, 4),
        ('19-page book', {(0,1)} | {(v,i) for v in (0,1) for i in range(2,21)}, 19, 1),
        ('K(4,4,4)', tripartite([range(4),range(4,8),range(8,12)]), 4, 4),
    ]
    for label, edges, expected_degree, expected_block in fixtures:
        points, lines = triangle_system(edges)
        inc, adj = incidence(len(points), lines)
        assert thin(adj)
        degree = max(map(len, inc))
        block = block_max_degree(len(points), lines)
        assert (degree, block) == (expected_degree, expected_block)
        colors = coloring(len(points), lines)
        print(label, 'max book', degree, 'max point degree in a block', block)
        if degree <= 3:
            print('  completion (original points, final points, final lines):',
                  complete(len(points), lines, colors))


if __name__ == '__main__':
    main()
