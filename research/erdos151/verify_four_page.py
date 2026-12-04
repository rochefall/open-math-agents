"""Star projection and signed-clause coloring for the four-page case of Erdős 151.
Python 3, standard library. Run without arguments to replay the checks.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product


def triangle_rows(edges):
    points = sorted({tuple(sorted(e)) for e in edges})
    index = {e: i for i, e in enumerate(points)}
    vertices = sorted({x for edge in points for x in edge})
    rows = []
    for t in combinations(vertices, 3):
        sides = list(combinations(t, 2))
        if all(e in index for e in sides):
            rows.append(tuple(index[e] for e in sides))
    return points, rows


def monochrome_free(rows, colors):
    return all(len({colors[x] ^ sign for x, sign in row}) == 2 for row in rows)


def matching(rows):
    owner = {}

    def augment(i, seen):
        for x, _ in rows[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or augment(owner[x], seen):
                owner[x] = i
                return True
        return False

    for i in range(len(rows)):
        if not augment(i, set()):
            return None
    return {i: x for x, i in owner.items()}


def even_cycle(arcs, allowed):
    """Exhaust simple directed cycles by their smallest vertex."""
    for start in sorted(allowed):
        path, used = [(start, 0)], {start}

        def visit(x, weight):
            for y, w in arcs[x]:
                if y not in allowed or y < start:
                    continue
                next_weight = weight ^ w
                if y == start:
                    if next_weight == 0:
                        return dict(path)
                elif y not in used:
                    used.add(y)
                    path.append((y, next_weight))
                    answer = visit(y, next_weight)
                    if answer is not None:
                        return answer
                    path.pop()
                    used.remove(y)
            return None

        answer = visit(start, 0)
        if answer is not None:
            return answer
    return None


def solve_signed(rows, goals=None):
    """Return (status, coloring). A matched system gets an exact yes/no.
    Even-cycle enumeration can take exponential time on large tight inputs.
    """
    goals = {} if goals is None else goals
    if any(len({x for x, _ in row}) != len(row) for row in rows):
        raise ValueError('each row must use distinct variables')
    representative = matching(rows)
    if representative is None:
        return 'no row matching', None
    variables = {x for row in rows for x, _ in row}
    arcs, pred = defaultdict(list), defaultdict(list)
    prescribed = {}
    for i, row in enumerate(rows):
        x = representative[i]
        sx = dict(row)[x]
        if i in goals:
            prescribed[x] = goals[i] ^ sx
            continue
        for y, sy in row:
            if x != y:
                weight = 1 ^ sx ^ sy
                arcs[x].append((y, weight))
                pred[y].append((x, weight))

    colors = {x: 0 for x in variables - set(representative.values())}

    colors.update(prescribed)

    def extend(seeds):
        queue = deque(seeds)
        while queue:
            y = queue.popleft()
            for x, weight in pred[y]:
                if x not in colors:
                    colors[x] = colors[y] ^ weight
                    queue.append(x)

    extend(list(colors))
    while len(colors) < len(variables):
        # The uncolored set is closed under outgoing arcs. A balanced cycle
        # anywhere in it is a valid seed. No cycle anywhere certifies failure.
        cycle = even_cycle(arcs, variables - colors.keys())
        if cycle is None:
            return 'unsplittable', None
        colors.update(cycle)
        extend(cycle)
    for i, row in enumerate(rows):
        values = {colors[x] ^ sign for x, sign in row}
        assert (goals[i] in values) if i in goals else (len(values) == 2)
    return 'split', colors


def project(triples):
    """Return reduced signed rows and the information needed to lift a coloring."""
    live = set(range(len(triples)))
    incident = defaultdict(set)
    for i, row in enumerate(triples):
        if len(set(row)) != 3:
            raise ValueError('rows must have three distinct points')
        for x in row:
            incident[x].add(i)
    queue = deque(x for x in incident if len(incident[x]) == 1)
    peeled = []
    while queue:
        pivot = queue.popleft()
        if len(incident[pivot]) != 1:
            continue
        i = next(iter(incident[pivot]))
        live.remove(i)
        peeled.append((i, pivot))
        for x in triples[i]:
            incident[x].remove(i)
            if len(incident[x]) == 1:
                queue.append(x)

    joins = {x: tuple(sorted(lines)) for x, lines in incident.items() if len(lines) == 2}
    count = Counter(i for ends in joins.values() for i in ends)
    keep = {}
    for x, (i, j) in joins.items():
        if count[i] > 1 and count[j] > 1:
            count[i] -= 1
            count[j] -= 1
        else:
            keep[x] = (i, j)
    near = defaultdict(list)
    for x, (i, j) in keep.items():
        near[i].append((j, x))
        near[j].append((i, x))

    stars = []
    signed = []
    while live:
        i = min(live)
        if len(near[i]) == 1:
            i = near[i][0][0]
        leaves = near[i]
        assert all(len(near[j]) == 1 for j, _ in leaves)
        pivots = {x for _, x in leaves}
        boundary = [(x, 0) for x in triples[i] if x not in pivots]
        live.remove(i)
        for j, x in leaves:
            live.remove(j)
            boundary.extend((y, 1) for y in triples[j] if y != x)
        if len({x for x, _ in boundary}) != len(boundary):
            raise ValueError('repeated boundary variable; check the Berge-triangle hypothesis')
        stars.append((i, leaves))
        signed.append(boundary)
    return signed, stars, peeled


def lift_colors(triples, stars, peeled, boundary):
    colors = dict(boundary)
    for center, leaves in stars:
        pivots = [x for _, x in leaves]
        for values in product((0, 1), repeat=len(pivots)):
            colors.update(zip(pivots, values))
            if all(len({colors[x] for x in triples[i]}) == 2
                   for i in [center] + [j for j, _ in leaves]):
                break
        else:
            raise AssertionError('failed to lift a split boundary')
    for i, pivot in reversed(peeled):
        a, b = [x for x in triples[i] if x != pivot]
        colors.setdefault(a, 0)
        colors.setdefault(b, 0)
        assert pivot not in colors
        colors[pivot] = 1 ^ colors[a]
    assert all(len({colors[x] for x in row}) == 2 for row in triples)
    return colors


def weighted_test(rows):
    degrees = Counter(x for row in rows for x, _ in row)
    return all(sum((Fraction(1, max(4, degrees[x])) for x, _ in row), Fraction()) >= 1
               for row in rows)


def hybrid_test(rows):
    """A tight signed row must live in the cubic or high-degree case."""
    degrees = Counter(x for row in rows for x,_ in row)
    cycle_method = True
    constant_high = True
    for row in rows:
        weight = sum((Fraction(1,degrees[x]) for x,_ in row), Fraction())
        if weight > 1:
            continue
        if weight < 1:
            return False
        cubic = len(row) == 3 and all(not sign and degrees[x] == 3 for x,sign in row)
        high = len(row) >= 4 and all(degrees[x] >= 4 for x,_ in row)
        anchors = {sign for x,sign in row if degrees[x] >= 4}
        cycle_method &= cubic or high
        constant_high &= cubic or len(anchors) == 2
    return cycle_method or constant_high


def tripartite(parts):
    return {tuple(sorted((x, y))) for a, b in combinations(parts, 2) for x in a for y in b}


def anchored_test(rows):
    """Pin every high-occurrence variable to zero and certify the remaining rows."""
    degrees = Counter(x for row in rows for x,_ in row)
    pins = {x for x, d in degrees.items() if d >= 4}
    free_rows, goals = [], {}
    for row in rows:
        fixed = {s for x,s in row if x in pins}
        if len(fixed) == 2:
            continue
        free = [(x,s) for x,s in row if x not in pins]
        if len(free) < 3:
            return None
        if fixed:
            goals[len(free_rows)] = 1 ^ next(iter(fixed))
        elif len(free) == 3 and any(s for _,s in free):
            return None
        free_rows.append(free)
    status, colors = solve_signed(free_rows, goals)
    assert status == 'split'
    # Variables only occurring in already-satisfied rows can be set arbitrarily.
    result = {x: colors.get(x,0) for x in degrees}
    assert monochrome_free(rows, result)
    return result


def local_profile(counts):
    a, b, c = sorted(counts)
    return c <= 3 or (a <= 2 and (b <= 2 or (b == 3 and c <= 6) or c <= 4))


def audit_host(edges):
    points, triples = triangle_rows(edges)
    degree = Counter(x for row in triples for x in row)
    hypothesis = max(degree.values(), default=0) <= 4 and all(
        min(degree[x] for x in row) <= 2 for row in triples)
    signed, stars, peeled = project(triples)
    local_four = max(degree.values(), default=0) <= 4 and all(
        max(degree[x] for x in row) <= 3 or min(degree[x] for x in row) <= 2 for row in triples)
    profile = all(local_profile([degree[x] for x in row]) for row in triples)
    uniform = all(max(degree[x] for x in row) <= 3 or
                  sorted(degree[x] for x in row)[0] <= 2 and sorted(degree[x] for x in row)[1] <= 3
                  for row in triples)
    anchored = anchored_test(signed)
    assert not uniform or anchored is not None
    if anchored is not None:
        lift_colors(triples, stars, peeled, anchored)
    hybrid = hybrid_test(signed)
    assert not profile or hybrid
    assert not local_four or hybrid
    weighted = weighted_test(signed)
    if hypothesis:
        assert weighted
    status, boundary = solve_signed(signed)
    if boundary is None and anchored is not None:
        assert status == 'no row matching'
        status, boundary = 'split', anchored
    if weighted or hybrid:
        assert status == 'split'
    if boundary is not None:
        colors = lift_colors(triples, stars, peeled, boundary)
        # Bare edges are included regardless of their color.
        red = {e for x, e in enumerate(points) if x not in degree or colors[x]}
        assert not triangle_rows(red)[1]
        assert all(any(points[x] in red for x in row) for row in triples)
        assert all(e in red for x, e in enumerate(points) if x not in degree)
    return hypothesis, weighted, status, len(signed), len(peeled), local_four, hybrid, profile, uniform


def brute_signed(rows):
    variables = sorted({x for row in rows for x, _ in row})
    return any(monochrome_free(rows, dict(zip(variables, bits)))
               for bits in product((0, 1), repeat=len(variables)))


def local_projection_test():
    tested = 0
    center = (0, 1, 2)
    for count in range(4):
        leaves = [(i, 3+2*i, 4+2*i) for i in range(count)]
        boundary = [(x, 0) for x in center[count:]]
        boundary += [(x, 1) for row in leaves for x in row[1:]]
        for bits in product((0, 1), repeat=len(boundary)):
            colors = dict(zip([x for x, _ in boundary], bits))
            predicted = monochrome_free([boundary], colors)
            possible = False
            for conn in product((0, 1), repeat=count):
                assignment = {**colors, **dict(enumerate(conn))}
                possible |= all(len({assignment[x] for x in t}) == 2 for t in [center, *leaves])
            assert possible == predicted
            tested += 1
    return tested


def audit_catalog(path):
    """Check the original graph6 catalogs from Brendan McKay's data archive."""
    import hashlib
    from pathlib import Path
    data = Path(path).read_bytes()
    known = {
        '546a249902101c97d3aa590f93e53366854bd0a6f405aa59bdb32d25c57f845a': (8, 12346),
        '839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123': (9, 274668),
    }
    n, expected = known[hashlib.sha256(data).hexdigest()]
    records = data.splitlines()
    assert len(records) == expected
    pairs = [(u, v) for v in range(1,n) for u in range(v)]
    counts = Counter()
    for row in records:
        assert row[0] == 63+n
        neighbors = [0] * n
        edges = set()
        for k, (u, v) in enumerate(pairs):
            if (row[1+k//6]-63) & (1 << (5-k%6)):
                edges.add((u,v))
                neighbors[u] |= 1 << v
                neighbors[v] |= 1 << u
        def clique_on_edge(u, v):
            common = neighbors[u] & neighbors[v]
            return any((common & (1 << x)) and (neighbors[x] & common) for x in range(n))
        if any(clique_on_edge(u, v) for u, v in edges):
            continue
        top = max((bin(neighbors[u] & neighbors[v]).count('1') for u,v in edges), default=0)
        hyp, weighted, status, _, _, local_four, hybrid, profile, uniform = audit_host(edges)
        counts['K4-free'] += 1
        counts['four-page hypothesis'] += int(hyp)
        counts['hypothesis with book exactly 4'] += int(hyp and top == 4)
        counts['four-three-three exclusion'] += int(local_four)
        counts['exclusion with book exactly four'] += int(local_four and top == 4)
        counts['hybrid certificate'] += int(hybrid)
        counts['uncapped local profile'] += int(profile)
        counts['single heavy side rule'] += int(uniform)
        counts['profile with book at least five'] += int(profile and top >= 5)
        counts['weighted certificate'] += int(weighted)
        counts[status] += 1
    totals = {8: (6431,6418,183,6431), 9: (103164,102718,5042,103149)}
    keys = ['K4-free','four-page hypothesis','hypothesis with book exactly 4','weighted certificate']
    assert tuple(counts[k] for k in keys) == totals[n]
    print('Catalog', n, dict(counts), flush=True)


def single_spine_fixture():
    # The octahedron and the heavy spine share one block: the spine is itself
    # one of its edges. The strip returns to a second edge in the main piece.
    edges = tripartite([range(3),range(3,6),range(6,9)]) - {(0,3)}
    path = (1,4,9,10,11,12,0,6)
    strip = {tuple(sorted(e)) for i in range(len(path)-2) for e in combinations(path[i:i+3],2)}
    graph = edges | strip
    points, triples = triangle_rows(graph)
    degrees = Counter(x for row in triples for x in row)
    heavy = [points[x] for x, d in degrees.items() if d > 3]
    assert heavy == [(1,4)] and degrees[points.index((1,4))] == 4
    assert any(all(degrees[x] >= 3 for x in row) for row in triples)
    # All four incidences of the unique spine are on one block: after
    # deleting the point, the four incident line vertices remain connected.
    spine = points.index((1,4))
    incident = defaultdict(list)
    for i, row in enumerate(triples):
        for x in row:
            incident[x].append(i)
    reached = {incident[spine][0]}
    queue = list(reached)
    while queue:
        i = queue.pop()
        for x in triples[i]:
            if x != spine:
                for j in incident[x]:
                    if j not in reached:
                        reached.add(j)
                        queue.append(j)
    assert set(incident[spine]) <= reached
    # Exhibit and check the incidence-matrix row dependence of eight faces.
    column_sum = Counter()
    for i, a in enumerate((1,2)):
        for j, b in enumerate((4,5)):
            for k, c in enumerate((6,7)):
                triangle = tuple(points.index(e) for e in ((a,b),(a,c),(b,c)))
                assert triangle in triples
                for x in triangle:
                    column_sum[x] += (-1)**(i+j+k)
    assert all(v == 0 for v in column_sum.values())
    assert audit_host(graph)[2] == 'split'
    print('Single four-page spine in an octahedral block: verified')
    path = (0,4,9,10,11,12,3,6)
    strip = {tuple(sorted(e)) for i in range(len(path)-2) for e in combinations(path[i:i+3],2)}
    before, _, status, _, _, after, hybrid, _, _ = audit_host(edges | strip)
    assert not before and after and hybrid and status == 'split'
    print('Connected mixed book-three/book-four example: verified')


def signed_matrix_test():
    result = Counter()
    for matrix in product((-1,0,1), repeat=9):
        rows = [[(j,int(matrix[3*i+j] < 0)) for j in range(3) if matrix[3*i+j]]
                for i in range(3)]
        status, _ = solve_signed(rows)
        if status != 'no row matching':
            assert (status == 'split') == brute_signed(rows)
        result[status] += 1
    assert sum(result.values()) == 3**9
    print('All signed 3-by-3 matrices:', dict(result))


def main():
    print('Star boundary patterns checked:', local_projection_test())
    signed_matrix_test()
    single_spine_fixture()
    for n in [6]:
        pairs = list(combinations(range(n), 2))
        k4s = [set(combinations(q, 2)) for q in combinations(range(n), 4)]
        counts = Counter()
        for mask in range(1 << len(pairs)):
            edges = {e for i, e in enumerate(pairs) if mask & (1 << i)}
            if any(k <= edges for k in k4s):
                continue
            hyp, weighted, status, _, _, local_four, hybrid, profile, uniform = audit_host(edges)
            counts['K4-free'] += 1
            counts['four-page hypothesis'] += int(hyp)
            counts['weighted certificate'] += int(weighted)
            counts[status] += 1
        assert counts['K4-free'] == 27626
        print('All six-vertex hosts:', dict(counts))
    # Exercise both outcomes of the exact signed-cycle criterion independently.
    tested = 0
    for signs in product((0, 1), repeat=6):
        rows = [[(0, signs[0]), (1, signs[1])],
                [(1, signs[2]), (2, signs[3])],
                [(2, signs[4]), (0, signs[5])]]
        status, _ = solve_signed(rows)
        assert (status == 'split') == brute_signed(rows)
        tested += 1
    fano = [[(x, 0) for x in (i, (i+1) % 7, (i+3) % 7)] for i in range(7)]
    assert solve_signed(fano)[0] == 'unsplittable' and not brute_signed(fano)
    print('Signed three-cycles:', tested, '; Fano plane: unsplittable')
    live_five = tripartite([range(2),range(2,5),range(5,10)])
    result = audit_host(live_five)
    assert result == (False, False, 'split', 15, 0, False, True, True, True)
    print('K(2,3,5), all 30 triangles of profile (2,3,5):', result)
    borderline = tripartite([range(2),range(2,5),range(5,11)])
    result = audit_host(borderline)
    assert result == (False, False, 'split', 18, 0, False, True, True, True)
    print('K(2,3,6), equality with degrees three and six:', result)
    pinned = tripartite([range(2),range(2,5),range(5,24)])
    result = audit_host(pinned)
    assert result[-1] and not result[-2] and result[4] == 0 and result[2] == 'split'
    print('K(2,3,19), all 114 triangles have profile (2,3,19):', result)
    unlimited = tripartite([range(2),range(2,4),range(4,23)])
    result = audit_host(unlimited)
    assert result[-1] and result[4] == 0 and result[2] == 'split'
    print('K(2,2,19), 19-page spines without private triangles:', result)
    base = tripartite([range(2), range(2, 6), range(6, 10)])
    result = audit_host(base)
    assert result == (True, True, 'split', 16, 0, True, True, True, False)
    print('K(2,4,4):', result)
    augmented = base | {(u, z) for u in (0, 2) for z in range(10, 27)}
    result = audit_host(augmented)
    assert result == (False, True, 'split', 16, 17, False, True, False, False)
    print('K(2,4,4) with a 21-page spine:', result)


if __name__ == '__main__':
    import sys
    main()
    for catalog in sys.argv[1:]:
        audit_catalog(catalog)
