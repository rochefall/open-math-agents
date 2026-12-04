"""Forest repair for a random-order triangle-free set and its exact coefficients."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial


def priority_weight(order, size):
    return Fraction(1, (order + 1) * comb(order, size))


@lru_cache(None)
def integrated_power(order, size, power, earlier_leaf=True):
    """Integrate z^power for an earlier parent, optionally after a chosen leaf."""
    return Fraction(1, (power + 1 + earlier_leaf) * (order + power + 1)
                    * comb(order + power, size + power + 1))


@lru_cache(None)
def cover_credit(order, size, cover, earlier_leaf=True):
    """One half times the integral of 1-(1-z^2)^cover."""
    return sum(((-1)**(k+1) * comb(cover, k)
                * integrated_power(order, size, 2*k, earlier_leaf)
                for k in range(1, cover+1)), Fraction(0))/2


def weight_vectors(order, edges, cover):
    """Nonnegative coefficients for the ordinary and degree-weighted counts."""
    ordinary = [priority_weight(order, j) for j in range(order+1)]
    credit = [cover_credit(order, j, cover)/cover for j in range(order)] + [Fraction(0)]
    for j in range(order, 0, -1):
        available = cover*(order-j)-2*edges
        if available < 0:
            credit[j] = min(credit[j], ordinary[j]/(-available))
        credit[j-1] = min(credit[j-1], (ordinary[j]+available*credit[j])/(cover*j))
    core = [ordinary[j]+(cover*(order-j)-2*edges)*credit[j]
            - (cover*j*credit[j-1] if j else 0) for j in range(order+1)]
    marked = [credit[j]+(credit[j-1] if j else 0) for j in range(order+1)]
    assert min(core) >= 0 and min(marked) >= 0
    return core, marked


def multiply(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return result


@lru_cache(None)
def singleton_book_credit(order, cover, book_cap):
    """Additional per-other-page credit when the earlier link has just two vertices."""
    limit = book_cap-1
    polynomial = [1]
    for _ in range(limit):
        polynomial = multiply(polynomial, [1, -1, 1])
    polynomial = [1-polynomial[0]]+[-x for x in polynomial[1:]]
    for _ in range(cover-1):
        polynomial = multiply(polynomial, [1, 0, -1])
    # There are two orientations, cancelling the factor 1/2 from forest parity.
    return sum((c*integrated_power(order, 1, i) for i,c in enumerate(polynomial)),
               Fraction(0))/limit


@lru_cache(None)
def pure_book_weight(order, size, cap):
    """Per r_ab, single orientation and BEFORE sharing among earlier leaves."""
    return sum(((-1)**(power+1)*comb(cap-1, power)
                * integrated_power(order, size, power)
                for power in range(1, cap)), Fraction(0)) / (2*(cap-1))


def exact_link_bonus(adj, cover):
    """Evaluate star counts from an explicit link, using only the exterior cover."""
    order = len(adj)
    total = Fraction(0)
    for a in range(order):
        neighbors = adj[a]
        residual = max(0, cover-bin(neighbors).count('1'))
        if not residual:
            continue
        @lru_cache(None)
        def counts(mask):
            if not mask:
                return {(0, 0): 1}
            bit = mask & -mask
            u = bit.bit_length()-1
            rest = mask ^ bit
            out = counts(rest).copy()
            for (size, contacts), number in counts(rest & ~adj[u]).items():
                key = size+1, min(2, contacts+bool(bit & neighbors))
                out[key] = out.get(key, 0)+number
            return out
        for (size, contacts), number in counts(((1 << order)-1) ^ (1 << a)).items():
            if contacts:
                total += number*cover_credit(order, size, residual, contacts == 1)
    return total


def check_book_coefficients(vertices, graph, observed, permutations_count):
    """Compare each root's paid star credit with its observed forest bonus."""
    neighbors = [set() for _ in vertices]
    for u, v in graph:
        neighbors[u].add(v)
        neighbors[v].add(u)
    cap = max((len(neighbors[u] & neighbors[v]) for u,v in graph), default=0)
    if cap < 2:
        return 0
    tested = 0
    for root in vertices:
        link = neighbors[root]
        d = len(link)
        bound = Fraction(0)
        for a in link:
            for b in neighbors[a] & link:
                pages = len(neighbors[a] & neighbors[b])-1
                if not pages:
                    continue
                exterior = link-{b}-neighbors[b]
                for size in range(len(exterior)+1):
                    ways = sum(1 for subset in combinations(exterior,size)
                               if all(v not in neighbors[u] for u,v in combinations(subset,2)))
                    bound += pages*ways*pure_book_weight(d,size+1,cap)/(size+1)
        assert bound <= Fraction(observed[root],2*permutations_count)
        tested += 1
    return tested


def test_forests(order=5):
    edges = list(combinations(range(order),2))
    vertices = range(order)
    triangles = list(combinations(vertices, 3))
    checked = tested_roots = 0
    for mask in range(1 << len(edges)):
        graph = {edge for i, edge in enumerate(edges) if mask >> i & 1}
        tris = [set(tri) for tri in triangles if all(pair in graph for pair in combinations(tri,2))]
        recovered_counts = [0]*order
        for perm in permutations(vertices):
            rank = {v:i for i,v in enumerate(perm)}
            blockers = defaultdict(list)
            for tri in tris:
                v = max(tri, key=rank.get)
                blockers[v].append(tri-{v})
            successful = set(vertices)-blockers.keys()
            color = {}
            for v in perm:
                if v in successful:
                    continue
                choices = set.intersection(*blockers[v])-successful
                if choices:
                    recovered_counts[v] += 1
                    parent = min(choices)
                    color[v] = 1-color[parent] if parent in color else 0
            for parity in (0,1):
                chosen = successful | {v for v,c in color.items() if c == parity}
                assert not any(tri <= chosen for tri in tris)
            checked += 1
        if all(not all(pair in graph for pair in combinations(four,2))
               for four in combinations(vertices,4)):
            tested_roots += check_book_coefficients(vertices,graph,recovered_counts,factorial(order))
    return checked, tested_roots


if __name__ == '__main__':
    # The 27-vertex local benchmark from verify_refined_obstruction.py.
    EDGES = {
        (0, 10), (0, 15), (1, 11), (1, 26), (2, 4), (2, 7), (2, 10),
        (2, 22), (2, 24), (2, 26), (3, 11), (3, 12), (3, 22), (3, 24),
        (3, 26), (4, 15), (5, 9), (5, 22), (6, 14), (6, 21), (7, 8),
        (7, 16), (8, 10), (8, 12), (8, 18), (8, 20), (8, 22), (8, 24),
        (8, 26), (9, 20), (9, 24), (9, 26), (10, 14), (12, 21), (13, 20),
        (13, 22), (13, 24), (13, 26), (14, 22), (14, 24), (14, 26), (15, 22),
        (15, 24), (15, 26), (16, 23), (16, 24), (16, 26), (17, 18), (17, 23),
        (17, 24), (17, 26), (19, 22), (19, 24), (19, 25), (21, 22), (21, 24),
        (21, 26), (25, 26),
    }
    adj = [0]*27
    for a,b in EDGES:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    score = 181*exact_link_bonus(adj,11)
    assert score == Fraction(186738903429702817537826987,219281004163330225846329600)
    checked, roots = test_forests()
    assert checked == 122880
    print(f'Checked {checked} graph/order pairs and book credits at {roots} roots; 181-fold link bonus {score}.')
