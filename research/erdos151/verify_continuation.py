#!/usr/bin/env python3
"""Replay the small-graph search and the arithmetic for the Erdős 151 continuation.

Python 3.8+; no dependencies. By default all two-colorings with absent edges
on five labelled vertices are checked. Pass --six for the longer six-vertex
replay. Published Ramsey independence bounds and the Folkman arrowing theorem
are external mathematical inputs; this script checks the explicit core graph.
"""
import argparse
from fractions import Fraction
from itertools import combinations


pop = getattr(int, 'bit_count', lambda n: bin(n).count('1'))


def vertices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def sparse_independence_step(adj, subset):
    """Construct a witness to 12 alpha + e >= 5 n in a K4-free graph."""
    if not subset:
        return 0
    inside = tuple(vertices(subset))
    degree = lambda x: pop((adj[x] & subset))
    v = min(inside, key=degree)
    def incident_count(removed):
        # Each internal edge has been counted twice in the degree sum.
        return sum(degree(x) for x in vertices(removed)) - sum(
            pop((adj[x] & removed)) for x in vertices(removed)) // 2
    def closed(chosen):
        removed = chosen
        for a in vertices(chosen):
            removed |= adj[a] & subset
        return removed
    options = [(v,)] + [pair for pair in combinations(vertices(adj[v] & subset), 2)
                         if not (adj[pair[0]] >> pair[1] & 1)]
    for option in options:
        chosen = sum(1 << x for x in option)
        removed = closed(chosen)
        if 12 * len(option) + incident_count(removed) >= 5 * pop(removed):
            return chosen | sparse_independence_step(adj, subset & ~removed)
    raise AssertionError("no valid induction step")


def small_replay(n):
    pairs = list(combinations(range(n), 2))
    edge = {pair: 1 << i for i, pair in enumerate(pairs)}
    def edges_of(t):
        return sum(edge[p] for p in combinations(t, 2))
    triangles = [(t, edges_of(t)) for t in combinations(range(n), 3)]
    fours = [edges_of(t) for t in combinations(range(n), 4)]
    size = 1 << len(pairs)
    rows = [tuple(0 for _ in range(n))]
    tri = [0] * size
    for g in range(1, size):
        bit = g & -g
        x, y = pairs[bit.bit_length() - 1]
        nbr = list(rows[g ^ bit])
        nbr[x] |= 1 << y
        nbr[y] |= 1 << x
        rows.append(tuple(nbr))
        tri[g] = sum(1 << j for j, (_, e) in enumerate(triangles) if g & e == e)
    graphs = nontrivial = overlapping = 0
    for g, graph in enumerate(rows):
        if any(g & f == f for f in fours):
            continue
        graphs += 1
        witness = sparse_independence_step(graph, (1 << n) - 1)
        assert all(not (graph[x] & witness) for x in vertices(witness))
        assert 12*pop(witness) + pop(g) >= 5*n
        blue = g
        while True:
            red = g ^ blue
            if not tri[blue] and tri[red]:
                red_rows = rows[red]
                missed = [triangles[j][0] for j in vertices(tri[red])]
                if all(any(pop(red_rows[x]) <= 2 for x in t) for t in missed):
                    insert, move = 0, 0
                    for x, old in enumerate(red_rows):
                        if not old:
                            continue
                        y = (old & -old).bit_length() - 1
                        if old & ~(graph[y] | (1 << y)):
                            continue
                        insert |= edge[tuple(sorted((x, y)))]
                        for w in vertices(rows[blue][x] & graph[y]):
                            move |= edge[tuple(sorted((x, w)))]
                    repaired_blue = (blue & ~move) | insert
                    assert not tri[repaired_blue] and not tri[g ^ repaired_blue]
                    nontrivial += 1
                    if any(set(a) & set(b) for a, b in combinations(missed, 2)):
                        overlapping += 1
            if not blue:
                break
            blue = (blue - 1) & g
    print(f"n={n}: {graphs} K4-free hosts; {nontrivial} nontrivial colorings repaired, "
          f"including {overlapping} with overlapping missed triangles.")


def exchange_obstruction():
    # A triple has private blue witnesses and red two-step paths at both ends.
    from itertools import product
    core_pairs = [(0, 1), (0, 2), (1, 2)]
    blue, red = set(), set(core_pairs)
    for x in range(3):
        red.add((x, 3+x))
    for w, (x, y) in enumerate(core_pairs, start=6):
        blue.update({(x, w), (y, w)})
        red.update({(3+x, w), (3+y, w)})
    def triangles(edges):
        return sum(all(e in edges for e in combinations(t, 2)) for t in combinations(range(9), 3))
    assert triangles(blue) == 0 and triangles(red) == 1
    graph = blue | red
    assert not any(all(e in graph for e in combinations(t, 2)) for t in combinations(range(9), 4))
    def repairs(b, r, pair):
        x, y = pair
        W = [w for w in range(9) if tuple(sorted((x,w))) in b and tuple(sorted((y,w))) in b]
        for sides in product((x, y), repeat=len(W)):
            moved = {tuple(sorted((v,w))) for v,w in zip(sides,W)}
            yield (b-moved)|{pair}, (r-{pair})|moved
    for edge in red:
        assert all(triangles(b) == 0 and triangles(r) >= 1 for b,r in repairs(blue, red, edge))
    b, r = next(repairs(blue, red, (0,1)))
    b, r = next(repairs(b, r, (3,6)))
    assert not triangles(b) and not triangles(r) and b|r == graph
    print("Nine-vertex exchange obstruction: every one-edge repair retains a red triangle; "
          "one neutral move followed by a second move clears it.")


def check_folkman_core():
    old = 785
    steps, power = set(), 1
    while power not in steps:
        steps.add(power)
        power = power * 53 % old
    assert len(steps) == 156 and (old-1) in steps and not any(d % 5 == 0 for d in steps)
    nbr = [sum(1 << ((x + d) % old) for d in steps) for x in range(old)]
    assert all(pop(row) == 156 for row in nbr)
    for y in vertices(nbr[0]):
        common = nbr[0] & nbr[y]
        assert pop(common) == 21
        assert all(not (nbr[w] & common) for w in vertices(common))
    special = (0,1,3,4,6,7,9,10,12,13,15,16,18,19,21,22,24,25,27,28,30,31,33,34,
               36,37,39,40,42,43,45,46,48,49,51,52,54,55,57,58,60,61,63,66,69,201,
               204,207,210,213,216,219,222,225,416,419,422,630,642,645)
    marked = sum(1 << x for x in special)
    assert pop(marked) == 60
    assert all(not (nbr[x] & nbr[y] & marked)
               for x, y in combinations(special, 2) if nbr[x] >> y & 1)
    count_edges = old*156//2 + len(special)
    count_triangles = old*156*21//6 + sum(pop((nbr[x] & marked)) for x in special)//2
    assert (count_edges, count_triangles) == (61290, 428881)
    # The published R(3,47) and R(3,49) graphs have orders 384 and 410.
    assert 384+410 >= 786 and 46+48 == 94
    p = Fraction(2, 5)
    for degree, coefficient, divisor in [(6, 3, 6), (7, 5, 12)]:
        possible_edges = Fraction(old*degree, 2)
        lower = (coefficient*314 - p*p*possible_edges)/divisor
        assert lower == Fraction(471, 5) and lower > 94
    print("G786 agrees with the published 61,290 edges and 428,881 triangles. "
          "Both block bounds give 471/5 free vertices per block before rounding.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--six", action="store_true", help="also enumerate every six-vertex coloring")
    args = parser.parse_args()
    check_folkman_core()
    exchange_obstruction()
    # Equality examples for the sharp sparse inequality: K3 and the complement
    # of the eight-vertex Wagner graph (cycle plus opposite pairs).
    for n in (3, 8):
        a = [sum(1 << y for y in range(n) if y != x and
                 (n == 3 or (x-y) % 8 not in {1,4,7})) for x in range(n)]
        alpha = max(pop(s) for s in range(1 << n)
                    if all(not (a[x] & s) for x in vertices(s)))
        assert 12*alpha + sum(pop(s) for s in a)//2 == 5*n
        assert all(not all(a[x] >> y & 1 for x,y in combinations(t,2)) for t in combinations(range(n),4))
    for n in range(3, 7 if args.six else 6):
        small_replay(n)


if __name__ == "__main__":
    main()
