"""Finite replays for the endpoint restoration theorem. Python 3, standard library."""
from collections import Counter
from itertools import combinations, permutations, product


def edge(x, y):
    return tuple(sorted((x, y)))


def edges_of(vertices):
    return {edge(x, y) for x, y in combinations(vertices, 2)}


def compatible(x, y, full):
    return x & y == 0 or x | y == full


def chain(mask, order):
    states = [mask]
    for i in order:
        mask ^= 1 << i
        states.append(mask)
    return states


def path_host(specs, cycle=False, copies=1):
    """Private path interiors, common page vertices, and one or more endpoint pairs."""
    page_count = len(specs[0][1])
    next_vertex = page_count
    links, rims = [], {}
    for mask, marks in specs:
        track = [marks[0]]
        destinations = list(marks[1:]) + ([marks[0]] if cycle else [])
        bit = (mask >> marks[0]) & 1
        for target in destinations:
            steps = 2 if bit == ((mask >> target) & 1) else 3
            for step in range(steps):
                if step == steps - 1:
                    vertex = target
                else:
                    vertex = next_vertex
                    next_vertex += 1
                rim = edge(track[-1], vertex)
                assert rim not in rims
                rims[rim] = bit
                bit ^= 1
                track.append(vertex)
            assert bit == (mask >> target) & 1
        links.append(track)
    edges = set(rims)
    for k in range(copies):
        u, v = -1-2*k, -2-2*k
        edges.add(edge(u, v))
        for center, track in zip((u, v), links):
            edges.update(edge(center, x) for x in track)
    return edges, rims, links


def triangles_of(edges):
    vertices = {x for e in edges for x in e}
    assert not any(edges_of(q) <= edges for q in combinations(vertices, 4))
    return [edges_of(q) for q in combinations(vertices, 3) if edges_of(q) <= edges]


def layer_masks(track, rims, r):
    """Exhaust actual spoke colors, independently of the implication argument."""
    vertices = list(dict.fromkeys(track))
    idx = {x: i for i, x in enumerate(vertices)}
    pairs = [(idx[x], idx[y], rims[edge(x, y)]) for x, y in zip(track, track[1:])]
    possible = set()
    for word in range(1 << len(vertices)):
        if all(not (((word >> i) & 1) == ((word >> j) & 1) == rim) for i, j, rim in pairs):
            possible.add(sum(((word >> idx[p]) & 1) << p for p in range(r)))
    return possible


def reachable(start, adjacency):
    seen, stack = {start}, [start]
    while stack:
        for y in adjacency[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def fixed_spine_2sat(triangles, fixed):
    """Decide the original triangle constraints after fixing exterior and spine."""
    unknown = sorted(set().union(*triangles) - set(fixed))
    ids = {e: i for i, e in enumerate(unknown)}
    arcs = [set() for _ in range(2 * len(unknown))]
    for tri in triangles:
        bits = {fixed[e] for e in tri if e in fixed}
        for forbidden in (0, 1):
            if 1-forbidden in bits:
                continue
            literals = [2*ids[e]+1-forbidden for e in tri if e not in fixed]
            assert len(literals) <= 2
            if not literals:
                return False
            a, b = literals[0], literals[-1]
            arcs[a ^ 1].add(b)
            arcs[b ^ 1].add(a)
    for i in range(len(unknown)):
        a, b = 2*i, 2*i+1
        if b in reachable(a, arcs) and a in reachable(b, arcs):
            return False
    return True


def test_host(r, specs, cycle=False):
    edges, rims, tracks = path_host(specs, cycle)
    triangles = triangles_of(edges)
    spine = edge(-1, -2)
    assert all(any(x < 0 for e in t for x in e) for t in triangles)
    counts = Counter(e for t in triangles for e in t)
    assert counts[spine] == r and max(d for e, d in counts.items() if e != spine) <= 3
    possible = [layer_masks(track, rims, r) for track in tracks]
    for (mask, order), masks in zip(specs, possible):
        expected = {mask, mask ^ ((1 << r)-1)} if cycle else set(chain(mask, order))
        assert masks == expected
    assert all(not compatible(x, y, (1 << r)-1) for x in possible[0] for y in possible[1])
    for bit in (0, 1):
        assert not fixed_spine_2sat(triangles, {**rims, spine: bit})
    recolored = {e: int(e not in rims and e != spine) for e in edges}
    assert all({recolored[e] for e in t} == {0, 1} for t in triangles)
    return len({v for e in edges for v in e}), len(edges), len(triangles), len(possible[0])*len(possible[1])


def test_no_private_case():
    specs = [(5, [0, 1, 2, 3]), (3, [0, 2, 1, 3])]
    edges, rims, _ = path_host(specs, copies=2)
    triangles = triangles_of(edges)
    d = Counter(e for tri in triangles for e in tri)
    assert min(d.values()) >= 2
    assert sorted(e for e in d if d[e] == 4) == [(-4, -3), (-2, -1)]
    assert sum(sorted(d[e] for e in t) == [3, 3, 4] for t in triangles) == 4
    # Start with a prescribed coloring on the second pair, then restore the first.
    p = (-2, -1)
    base = {e: int(e not in rims and e != (-4, -3))
            for e in edges if -1 not in e and -2 not in e}
    assert all(len({base[e] for e in t}) == 2 for t in triangles if t <= base.keys())
    assert any(fixed_spine_2sat(triangles, {**base, p: bit}) for bit in (0, 1))
    return len(triangles), dict(sorted(Counter(d.values()).items()))


def check_cut_characterization():
    """All subgraphs of K(2,3), all mark sets, all oriented edges, and all spoke words."""
    pairs = [(a, b) for a in (0, 1) for b in (2, 3, 4)]
    base_word = 28
    universal = {}
    orientation_count = 0
    for choices in product((-1, 0, 1), repeat=len(pairs)):
        edges = tuple(e for e, flag in zip(pairs, choices) if flag != -1)
        rims = {e: flag for e, flag in zip(pairs, choices) if flag != -1}
        legal = [w for w in range(32)
                 if all(not ((w >> x) & 1 == (w >> y) & 1 == b) for (x, y), b in rims.items())]
        marks = universal.setdefault(edges, set(range(32)))
        marks.intersection_update(s for s in range(32) if any((w & s) in (0, s) for w in legal))
        orientation_count += 1
    for edges, always in universal.items():
        for s in range(32):
            a, b = s & (31 ^ base_word), s & base_word
            # Minimize cut size over all shores separating A from B.
            cut = min(sum(((shore >> x) ^ (shore >> y)) & 1 for x, y in edges)
                      for shore in range(32) if shore & a == a and shore & b == 0)
            assert (cut <= 1) == (s in always)
    return len(universal)*32, orientation_count


def threshold_census():
    counts = []
    for r in range(1, 7):
        full = (1 << r) - 1
        left_orders = [chain(a, range(r)) for a in range(full+1)]
        # Each bit of 'incompatible' stands for one entire right spoke vector.
        incompatible = [sum(1 << b for b in range(full+1)
                            if all(not compatible(x, b, full) for x in left))
                        for left in left_orders]
        all_orders = list(permutations(range(r)))
        bad, best = 0, None
        for b in range(full+1):
            for order in all_orders:
                states = sum(1 << y for y in chain(b, order))
                for a, mask in enumerate(incompatible):
                    if mask & states != states:
                        continue
                    bad += 1
                    flips = sum(((a >> i) ^ (a >> (i+1))) & 1 for i in range(r-1))
                    flips += sum(((b >> i) ^ (b >> j)) & 1 for i, j in zip(order, order[1:]))
                    best = flips if best is None else min(best, flips)
        counts.append((r, (full+1)**2 * len(all_orders), bad, best))
    assert [x[2] for x in counts] == [0, 0, 0, 0, 0, 788] and counts[-1][3] == 6
    return counts


def partitions(count):
    """All partitions of the labeled pages, encoded as tuples of bit masks."""
    states = {()}
    for i in range(count):
        states = {tuple(sorted(p[:j] + (p[j] | 1 << i,) + p[j+1:]))
                  for p in states for j in range(len(p))} | {
                      tuple(sorted((*p, 1 << i))) for p in states}
    return sorted(states)


def layer_signature(blocks, base, forest):
    balanced = all(2*bin(base & g).count('1') == bin(g).count('1') for g in blocks)
    if not balanced:
        return None
    # Normalize a pair partition by the smaller of its two masks.
    original = min(base, 15 ^ base)
    possible = {original}
    if len(blocks) == 2:
        flipped = base ^ blocks[0]
        possible.add(min(flipped, 15 ^ flipped))
    both = {original} if len(blocks) == 2 and forest else possible
    return frozenset(possible), frozenset(both)


def forest_edges(n):
    pairs = list(combinations(range(n), 2))
    for word in range(1 << len(pairs)):
        chosen = [e for i, e in enumerate(pairs) if word >> i & 1]
        adj = [set() for _ in range(n)]
        for u, v in chosen:
            if v in reachable(u, adj):
                break
            adj[u].add(v)
            adj[v].add(u)
        else:
            yield chosen


def enumerate_orientation_masks(blocks, base, forest):
    families = set()
    for bits in product((0, 1), repeat=len(forest)):
        arcs = [(v, u) if bit else (u, v) for (u, v), bit in zip(forest, bits)]
        masks = 0
        for value in range(1 << len(blocks)):
            if any((value >> u & 1) > (value >> v & 1) for u, v in arcs):
                continue
            color = base
            for j, block in enumerate(blocks):
                if value >> j & 1:
                    color ^= block
            masks |= 1 << color
        families.add(masks)
    return frozenset(families)


def check_four_page_rule():
    instances = {}
    total = 0
    for blocks in partitions(4):
        for forest in forest_edges(len(blocks)):
            for base in range(16):
                sig = layer_signature(blocks, base, forest)
                families = enumerate_orientation_masks(blocks, base, forest)
                instances[(families, sig)] = True
                total += 1
    # Precompute which right masks can accompany at least one mask from each family.
    partners = {}
    for families, _ in instances:
        for masks in families:
            if masks not in partners:
                partners[masks] = sum(1 << y for y in range(16) if
                    any((masks >> x & 1) and compatible(x, y, 15) for x in range(16)))
    profiles = list(instances)
    for fam, sig in profiles:
        for other, alt in profiles:
            predicted = sig is None or alt is None or bool(sig[0] & alt[1] or sig[1] & alt[0])
            actual = all(partners[left] & right for left in fam for right in other)
            assert predicted == actual
    return total, len(profiles), len(profiles)**2


def odd_cycle_host(r, obstruction=False, copies=1):
    """Use explicit path segments; edges of each segment have alternating rim labels."""
    page_order = list(range(r))
    second = [0, 2, 4, 1, 3] if obstruction else page_order
    next_vertex = r
    tracks, rims = [], {}
    for side, order in enumerate((page_order, second)):
        pattern = ([0, 0, 0, 1, 1], [0, 1, 1, 0, 1])[side] if obstruction else [i % 2 for i in order]
        track = [order[0]]
        for i, target in enumerate(order[1:] + order[:1]):
            length = 3 if obstruction or i == r-1 else 2
            bit = pattern[i]
            for j in range(length):
                if j == length-1:
                    nxt = target
                else:
                    nxt = next_vertex
                    next_vertex += 1
                rims[edge(track[-1], nxt)] = bit
                bit ^= 1
                track.append(nxt)
        tracks.append(track)
    edges = set(rims)
    for k in range(copies):
        u, v = -1-2*k, -2-2*k
        edges.add(edge(u, v))
        for center, track in zip((u, v), tracks):
            edges.update(edge(center, x) for x in track)
    return edges, tracks, rims


def odd_cycle_checks():
    edges, tracks, rims = odd_cycle_host(5, obstruction=True)
    tri = triangles_of(edges)
    masks = [layer_masks(t, rims, 5) for t in tracks]
    assert masks == [{5, 6, 7, 10, 11, 13, 14, 15, 22}, {3, 6, 7, 12, 14}]
    assert not any(compatible(x, y, 31) for x in masks[0] for y in masks[1])
    assert not any(fixed_spine_2sat(tri, {**rims, (-2, -1): c}) for c in (0, 1))
    recolor = {e: int(e not in rims and e != (-2, -1)) for e in edges}
    assert all({recolor[e] for e in t} == {0, 1} for t in tri)
    odd_bad = (len({x for e in edges for x in e}), len(edges), len(tri))
    edges, tracks, rims = odd_cycle_host(9, copies=2)
    tri = triangles_of(edges)
    degree = Counter(e for t in tri for e in t)
    assert min(degree.values()) == 2
    assert sorted(e for e in degree if degree[e] >= 4) == [(-4, -3), (-2, -1)]
    assert sum(sorted(degree[e] for e in t) == [3, 3, 9] for t in tri) == 18
    # The actual link quotient has exactly one odd closing segment in each component.
    for side, track in enumerate(tracks):
        marked = [i for i, x in enumerate(track) if x < 9]
        assert [v-u for u, v in zip(marked, marked[1:])] == [2]*8+[3]
    return odd_bad, (len(tri), dict(sorted(Counter(degree.values()).items())))


def reduced_cycle_masks(r, order, odd):
    """All most restrictive labels on independent path segments of the specified cycle parity."""
    full = (1 << (1 << r)) - 1
    limits = []
    for i, j in zip(order, order[1:]+order[:1]):
        limits.append([sum(1 << w for w in range(1 << r)
                           if ((w >> i & 1), (w >> j & 1)) != (a, b))
                       for a, b in product((0, 1), repeat=2)])
    families = set()
    for labels in product(range(4), repeat=r):
        if sum(x in (0, 3) for x in labels) % 2 != odd:
            continue
        options = full
        for limit, label in zip(limits, labels):
            options &= limit[label]
        families.add(options)
    return families


def four_cycle_census():
    r = 4
    bad = []
    for left_odd, right_odd in [(0, 0), (0, 1), (1, 1)]:
        lfamily = reduced_cycle_masks(r, tuple(range(r)), left_odd)
        rfamily = set()
        for perm in permutations(range(1, r)):
            rfamily |= reduced_cycle_masks(r, (0, *perm), right_odd)
        failures = 0
        for masks in lfamily:
            partners = sum(1 << y for y in range(16) if any(
                (masks >> x & 1) and compatible(x, y, 15) for x in range(16)))
            failures += sum(not partners & other for other in rfamily)
        bad.append(failures)
    assert bad[0] > 0 and bad[1:] == [0, 0]
    return bad


def segment_labelings(order):
    """An odd cycle with five marks. Each active segment excludes one endpoint pair."""
    limits = []
    for i, j in zip(order, order[1:]+order[:1]):
        limits.append([sum(1 << word for word in range(32)
                           if (word >> i & 1, word >> j & 1) != (a, b))
                       for a, b in product((0, 1), repeat=2)])
    for labels in product(range(4), repeat=5):
        odd = sum(int(pair in (0, 3)) << i for i, pair in enumerate(labels))
        if bin(odd).count('1') % 2 == 0:
            continue
        start = sum((pair >> 1) << i for i, pair in enumerate(labels))
        permitted = (1 << 32)-1
        for limit, label in zip(limits, labels):
            permitted &= limit[label]
        yield odd, start, permitted


def repair_rows(left_odd, right_odd, bad):
    """Choose exterior NAE rows with disjoint host-edge variables."""
    if not bad:
        return []
    if len(bad) == 20:
        assert left_odd == right_odd == 31
        return [(0, ((0, 0), (1, 0), (2, 1))),
                (0, ((2, 0), (3, 1), (4, 1))),
                (1, ((0, 0), (1, 0), (3, 1))),
                (1, ((0, 1), (3, 0), (4, 1)))]
    for side, parity in enumerate((left_odd, right_odd)):
        for indices in combinations(range(5), 3):
            for offsets in product((0, 1) if parity == 31 else (0,), repeat=3):
                row = tuple(zip(indices, offsets))
                if all(len({((state[side] >> i) & 1) ^ k for i, k in row}) == 1
                       for state in bad):
                    return [(side, row)]
    raise AssertionError('missing repair certificate')


def five_cycle_repair_census():
    # Fix the first cyclic order; choose the least mark as the origin and
    # drop reversed orders for the other cycle. Rim labels remain unrestricted.
    left = []
    for parity, start, permitted in segment_labelings(tuple(range(5))):
        partners = sum(1 << y for y in range(32) if any(
            (permitted >> x & 1) and compatible(x, y, 31) for x in range(32)))
        left.append((parity, start, partners))
    counts, repairs = Counter(), Counter()
    trials = 0
    for rest in permutations(range(1, 5)):
        if rest[0] > rest[-1]:
            continue
        order = (0, *rest)
        blocked = {}
        for q, right_start, permitted in segment_labelings(order):
            for p, left_start, partners in left:
                trials += 1
                if not partners & permitted:
                    blocked.setdefault((p, q), set()).add((left_start, right_start))
        all_parities = [p for p in range(32) if bin(p).count('1') % 2]
        for p, q in product(all_parities, repeat=2):
            bad = blocked.get((p, q), set())
            counts[len(bad)] += 1
            if len(bad) == 20:
                assert order == (0, 2, 4, 1, 3)
            rows = repair_rows(p, q, bad)
            repairs[len(rows)] += 1
            used = set()
            for side, row in rows:
                assert len({i for i, _ in row}) == 3
                for index, offset in row:
                    slot = (side, index, offset)
                    assert slot not in used and (offset == 0 or (p, q)[side] == 31)
                    used.add(slot)
            # Recheck the certificate independently as equality of the actual
            # three alternating edge labels, rather than with a mask table.
            for state in bad:
                def labels(side, row):
                    return [((state[side] >> i) & 1) ^ offset for i, offset in row]
                assert any(a == b == c for a, b, c in (labels(side, row) for side, row in rows))
    assert counts == {0: 2901, 2: 165, 4: 5, 20: 1}
    assert repairs == {0: 2901, 1: 170, 4: 1}
    assert trials == 3145728
    return trials, dict(sorted(counts.items())), dict(sorted(repairs.items()))


def host_triangles(edges):
    adj = {}
    for x, y in edges:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    triangles = []
    for x, y in edges:
        common = adj[x] & adj[y]
        assert all(not (adj[z] & common) for z in common), 'four-clique'
        triangles.extend(edges_of((x, y, z)) for z in common if y < z)
    return triangles


def mixed_coloring(rows):
    """Small-fixture NAE solver, with unit propagation and checked reconstruction."""
    def search(colors):
        while True:
            undecided = []
            forced = False
            for row in rows:
                seen = {colors[x] for x in row if x in colors}
                if len(seen) == 2:
                    continue
                free = [x for x in row if x not in colors]
                if not free:
                    return None
                if len(free) == 1 and seen:
                    colors[free[0]] = 1-next(iter(seen))
                    forced = True
                    break
                undecided.append(free)
            if not forced:
                break
        if not undecided:
            return colors
        variable = Counter(x for row in undecided for x in row).most_common(1)[0][0]
        for bit in (0, 1):
            answer = search({**colors, variable: bit})
            if answer is not None:
                return answer
        return None
    result = search({})
    assert result is not None
    for row in rows:
        for x in row:
            result.setdefault(x, 0)
    assert all(len({result[x] for x in row}) == 2 for row in rows)
    return result


def restore_track(track, assigned, c, exterior):
    """Two-state dynamic program retaining actual spoke colors on a closed track."""
    for initial in (0, 1):
        options = {initial: [initial]} if track[0] not in assigned or initial == c else {}
        for i, (x, y) in enumerate(zip(track, track[1:])):
            next_options = {}
            for previous, history in options.items():
                for new in (0, 1):
                    if y in assigned and new != c:
                        continue
                    if i+1 == len(track)-1 and new != initial:
                        continue
                    if len({previous, new, exterior[edge(x, y)]}) == 2:
                        next_options[new] = history+[new]
            options = next_options
        if options:
            return dict(zip(track, next(iter(options.values()))))
    raise AssertionError('link constraints did not extend')


def routing_fixture(r, other_order, return_graph=False):
    # Both rim cycles have length 3r. Add two actual exterior triangles on
    # every rim edge so all chosen rim variables use their third occurrence.
    orders = [list(range(r)), other_order]
    tracks = []
    nxt = r
    rims = set()
    for order in orders:
        track = [order[0]]
        for x in order[1:]+order[:1]:
            track.extend([nxt, nxt+1, x])
            nxt += 2
        tracks.append(track)
        rims.update(edge(x, y) for x, y in zip(track, track[1:]))
    edges = rims | {(-2, -1)}
    for u, track in zip((-1, -2), tracks):
        edges.update(edge(u, x) for x in track)
    for a, b in rims:
        for _ in range(2):
            edges.update([edge(a, nxt), edge(b, nxt)])
            nxt += 1
    triangles = host_triangles(edges)
    degree = Counter(x for row in triangles for x in row)
    assert degree[(-2, -1)] == r and max(d for x, d in degree.items() if x != (-2, -1)) <= 3
    full = (1 << r)-1
    candidates = []
    for word in range(1, full):
        count = bin(word).count('1')
        if min(count, r-count) < 2:
            continue
        cut = sum(((word >> a) ^ (word >> b)) & 1 for order in orders
                  for a, b in zip(order, order[1:]+order[:1]))
        h = r-cut//2
        if h <= 3:
            candidates.append((h, word))
    # Use the largest allowed cost to exercise the shared point at capacity.
    cost, bits = max(candidates)
    shores = [{p for p in range(r) if bits >> p & 1}, {p for p in range(r) if not bits >> p & 1}]
    augmented = [row for row in triangles if all(x >= 0 for e in row for x in e)]
    hub = 'new point'
    added = []
    for track, shore in zip(tracks, shores):
        ring = track[:-1]
        positions = sorted(i for i, x in enumerate(ring) if x in shore)
        for a, b in zip(positions, positions[1:]+[positions[0]+len(ring)]):
            gap = b-a
            path = [ring[i % len(ring)] for i in range(a, b+1)]
            e = [edge(x, y) for x, y in zip(path, path[1:])]
            if gap == 3:
                added.append({e[0], e[-1], hub})
            elif gap % 2:
                assert gap >= 5
                added.append({e[0], e[2], e[4]})
    rows = augmented + added
    assert sum(hub in row for row in added) == cost
    assert max(Counter(x for row in rows for x in row).values()) <= 3
    neighbors = {i: {} for i in range(len(rows))}
    for i, j in combinations(range(len(rows)), 2):
        intersection = rows[i] & rows[j]
        assert len(intersection) <= 1
        if intersection:
            point = next(iter(intersection))
            neighbors[i][j] = point
            neighbors[j][i] = point
    for i, others in neighbors.items():
        for j, k in combinations(others, 2):
            if k in neighbors[j]:
                assert len({others[j], others[k], neighbors[j][k]}) == 1
    colors = mixed_coloring(rows)
    c = colors.get(hub, 0)
    colors[(-2, -1)] = 1-c
    for u, track, shore in zip((-1, -2), tracks, shores):
        extension = restore_track(track, shore, c, colors)
        colors.update({edge(u, x): b for x, b in extension.items()})
    assert all({colors[e] for e in tri} == {0, 1} for tri in triangles)
    if return_graph:
        return edges, colors, nxt+2
    return nxt+2, len(triangles), cost, len(added)-cost


def connected_spines():
    edges, first, n = routing_fixture(11, [0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9], True)
    second = {edge(x+n, y+n): b for (x, y), b in
              ((e, first[e]) for e in edges)}
    both = {**{e: first[e] for e in edges}, **second}
    # Glue the exterior incidences by a strip of two triangles. The two
    # original edges are on private exterior vertices with degree to spare.
    x, y = next(e for e in sorted(edges) if n-3 in e)
    c, d = x+n, y+n
    both.update({edge(x, c): 1-first[edge(x,y)], edge(y, c): 0,
                 edge(y, d): 1-second[edge(c,d)]})
    triangles = host_triangles(set(both))
    counts = Counter(e for tri in triangles for e in tri)
    assert sorted(counts[e] for e in counts if counts[e] > 3) == [11, 11]
    assert len(triangles) == 420
    assert all({both[e] for e in tri} == {0, 1} for tri in triangles)
    return 2*n, len(triangles)


if __name__ == '__main__':
    print('Uniform monochromatic-set test (graph/mark sets, rim colorings):', check_cut_characterization())
    print('Doubled four-page example (triangles, books):', test_no_private_case())
    print('Four-page cycles (vertices, edges, triangles, paired masks):',
          test_host(4, [(3, [0, 1, 2, 3]), (5, [0, 1, 2, 3])], cycle=True))
    print('Six-page paths (vertices, edges, triangles, paired masks):',
          test_host(6, [(25, list(range(6))), (11, [0, 2, 4, 1, 3, 5])]))
    print('Four-page rule (input layers, distinct profiles, ordered profile pairs):', check_four_page_rule())
    print('Odd-cycle obstruction and doubled nine-page family:', odd_cycle_checks())
    print('Four-cycle mask-profile failures (even/even, even/odd, odd/odd):', four_cycle_census())
    print('Five-page odd-cycle repair (labelings, shape frequencies, rows per shape):', five_cycle_repair_census())
    print('Restored eleven-page host (vertices, triangles, short lines, long lines):',
          routing_fixture(11, [0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9]))
    print('Connected two-spine host (vertices, triangles):', connected_spines())
    print('Normalized path thresholds (pages, systems, failures, minimum parity changes):')
    for entry in threshold_census():
        print(*entry)
