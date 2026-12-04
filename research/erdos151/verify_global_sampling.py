#!/usr/bin/env python3
"""Exact finite certificate and independent small-graph replay for Erdős 151.

Run with Python 3.8 or later. All arithmetic in the threshold test is integral
or rational. The orders of published Ramsey witnesses are input data.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def survival(slots, book):
    """Lower bound for a random-priority survivor, padded to this many slots."""
    counts = [1]
    if slots:
        counts.append(slots)
    edges = slots * book // 2
    if slots >= 2:
        counts.append(max(0, choose(slots, 2) - edges))
    if slots >= 3:
        def independent_triples(e):
            d, remainder = divmod(2 * e, slots)
            adjacent_pairs = ((slots - remainder) * choose(d, 2)
                              + remainder * choose(d + 1, 2))
            return choose(slots, 3) - (slots - 2) * e + adjacent_pairs
        cap = min(edges, slots * slots // 4)
        counts.append(max(0, min(independent_triples(e) for e in range(cap + 1))))
    for j in range(1, slots + 1):
        extensions = counts[j - 1] * max(0, slots - (j - 1) * (book + 1))
        lower = (extensions + j - 1) // j
        if j < len(counts):
            counts[j] = max(counts[j], lower)
        else:
            counts.append(lower)
    return sum((Fraction(count, comb(slots, j)) for j, count in enumerate(counts)),
               Fraction(0)) / (slots + 1)


def independent_threshold(degree, book, target):
    """Order sufficient for an independent target-set in the extension region."""
    bound = 1
    for j in range(1, target):
        # A neighborhood is triangle-free and has maximum degree at most book.
        bound += 1 + min(degree, (book + 1) * j, comb(j + 2, 2) - 1)
    return bound


def certified_order(k, book, matching):
    """Order sufficient for a free k-set, unless maximum degree already suffices."""
    bounds = [k]
    for degree in range(1, k):
        p = survival(degree, book)
        if matching:
            pm = survival(degree - 1, book)
            p = min(p, pm - pm * pm / 2)
        sampling = int((k - 1) / p) + 1
        excluded = 1 + degree * (1 + int(matching) + book * (book - 1) // 2)
        extension = excluded + independent_threshold(degree, book, k - degree)
        bounds.append(min(sampling, extension))
    return max(bounds)


# Key k means a triangle-free graph of the listed order with alpha <= k-1.
# Furini et al., "Known numbers" and "Results" (the explicit circulants).
# Wu, Su, Luo and Xu, EJC 2010 for k=22,23. For k=2 use one edge.
WITNESSES = {
    2: 2, 3: 5, 4: 8, 5: 13, 6: 16, 7: 21, 8: 26, 9: 35, 10: 38,
    11: 45, 12: 48, 13: 57, 14: 63, 15: 72, 16: 78, 17: 91, 18: 97,
    19: 105, 20: 110, 22: 130, 23: 136, 24: 150, 25: 159, 26: 162,
    28: 180, 29: 193, 30: 198, 31: 209, 32: 218, 33: 229, 34: 238,
    35: 252, 36: 260, 37: 271, 38: 280, 39: 293, 40: 304, 41: 316,
    42: 326, 43: 339, 44: 347, 45: 363, 46: 370, 47: 384, 48: 390,
    49: 410,
}


def ramsey_orders(max_k):
    orders = [0]
    for alpha in range(1, max_k):
        orders.append(max(size + orders[alpha - k + 1]
                          for k, size in WITNESSES.items() if k <= alpha + 1))
    return [x + 1 for x in orders]


def graph_replay(order):
    """Enumerate all graphs and independent marking outcomes at this order."""
    pairs = list(combinations(range(order), 2))
    triples = list(combinations(range(order), 3))
    masks = range(1 << order)
    size = lambda s: bin(s).count('1')
    total = factor_checks = 0
    for code in range(1 << len(pairs)):
        edges = [edge for bit, edge in enumerate(pairs) if code >> bit & 1]
        edge_set = set(edges)
        triangles = [sum(1 << x for x in t) for t in triples
                     if all(e in edge_set for e in combinations(t, 2))]
        bare = [(x, y) for x, y in edges if not any(t >> x & 1 and t >> y & 1
                                                      for t in triangles)]
        obstruction = triangles + [(1 << x) | (1 << y) for x, y in bare]
        beta_lower = max(size(s) for s in masks if all(s & a != a for a in obstruction))
        single = [0] * order
        joint = dict.fromkeys(bare, 0)
        books = {}
        for t in triangles:
            spine = next(e for e in edges if all(t >> x & 1 for x in e))
            bits = sum(1 << x for x in spine)
            books[bits] = books.get(bits, 0) | (t ^ bits)
        groups = list(books.items()) + [(1 << x, 1 << y) for x, y in bare]
        charges = [[0] * (order + 1) for group in groups]
        for marks in masks:
            kept = marks
            for t in triangles:
                if marks & t == t:
                    kept &= ~t
            assert all(kept & t != t for t in triangles)
            for x in range(order):
                single[x] += (kept >> x) & 1
            for x, y in bare:
                joint[x, y] += (kept >> x & 1) * (kept >> y & 1)
            bill = 0
            for index, (spine, pages) in enumerate(groups):
                if marks & spine == spine and marks & pages:
                    charges[index][size(marks)] += 1
                    bill += 1
            assert size(marks) - bill <= beta_lower
        for (x, y), count in joint.items():
            assert count * len(masks) == single[x] * single[y]
            factor_checks += 1
        assert len(masks) * sum(single) <= (len(masks) ** 2 * beta_lower
                                              + sum(single[x] * single[y] for x, y in bare))
        for (spine, pages), observed in zip(groups, charges):
            r, t = size(spine), size(pages)
            for s in range(order + 1):
                assert observed[s] == choose(order-r, s-r) - choose(order-r-t, s-r)
        if not any(all(e in edge_set for e in combinations(four, 2))
                   for four in combinations(range(order), 4)):
            degree = max((sum(x in e for e in edges) for x in range(order)), default=0)
            book = max((sum(t >> x & t >> y & 1 for t in triangles) for x, y in edges), default=0)
            # Check the lower bound against the exact local independence polynomial.
            for v in range(order):
                link = [t ^ (1 << v) for t in triangles if t >> v & 1]
                nbr = [x for x in range(order) if x != v and tuple(sorted((x, v))) in edge_set]
                counts = [0] * (len(nbr) + 1)
                for s in masks:
                    if not s & ~sum(1 << x for x in nbr) and all(s & t != t for t in link):
                        counts[size(s)] += 1
                prob = sum((Fraction(z, comb(len(nbr), j)) for j, z in enumerate(counts)),
                           Fraction(0)) / (len(nbr) + 1)
                assert prob >= survival(degree, book)
        total += 1
    return total, factor_checks


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--six', action='store_true', help='replay all labeled graphs of order six as well')
    args = parser.parse_args()
    orders = ramsey_orders(53)
    for matching, last in [(True, 50), (False, 52)]:
        for k in range(1, last + 1):
            need = certified_order(k, 3, matching)
            assert need <= orders[k - 1], (k, need, orders[k - 1])
        print(f"Book bound 3, bare {'matching' if matching else 'graph empty'}: "
              f"every threshold 1 through {last} certified.")
    for order in ([5, 6] if args.six else [5]):
        g, e = graph_replay(order)
        print(f"All {g} labeled graphs of order {order}: {e} bare-edge factorization checks, "
              "all marking outcomes and all fixed-size book costs verified.")
