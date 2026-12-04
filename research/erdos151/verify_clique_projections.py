"""Check clique-preserving partitions and weighted sampling identities."""
from fractions import Fraction
from itertools import combinations, product


def coarsenings(n):
    def extend(partition):
        if len(partition) == n:
            yield partition
            return
        for label in range(max(partition, default=-1) + 2):
            yield from extend(partition + (label,))

    yield from extend(())


def faces(n, edges):
    cliques = []
    for size in range(2, n + 1):
        for vertices in combinations(range(n), size):
            if all(edge in edges for edge in combinations(vertices, 2)):
                cliques.append(frozenset(vertices))
    return [s for s in cliques if not any(s < t for t in cliques)]


def test_quotients(n):
    pairs = tuple(combinations(range(n), 2))
    checks = good = 0
    for mask in range(1 << len(pairs)):
        edges = {uv for i, uv in enumerate(pairs) if mask >> i & 1}
        host = faces(n, edges)
        if any(len(k) > 3 for k in host):
            continue
        for p in coarsenings(n):
            if any(p[u] == p[v] for u, v in edges):
                continue
            qn = max(p) + 1
            qe = {tuple(sorted((p[u], p[v]))) for u, v in edges}
            template = faces(qn, qe)
            if any(len(k) > 3 for k in template):
                continue
            maps_bare = all(frozenset(p[x] for x in k) in template
                            for k in host if len(k) == 2)
            preserves = all(any(l <= {p[x] for x in k} for l in template)
                            for k in host)
            assert maps_bare == preserves
            checks += 1
            good += preserves
            if preserves:
                for mask_q in range(1 << qn):
                    subset = {i for i in range(qn) if mask_q >> i & 1}
                    if not any(k <= subset for k in template):
                        lifted = {x for x in range(n) if p[x] in subset}
                        assert not any(k <= lifted for k in host)
    return checks, good


def test_sampling():
    checked = 0
    s = 4
    for weights in product(range(1, 7), repeat=3):
        probs = [Fraction(min(w,s),s) for w in weights]
        mean = 0
        for choices in product((False, True), repeat=len(weights)):
            prob = Fraction(1)
            for chosen, p in zip(choices, probs):
                prob *= p if chosen else 1-p
            mean += prob * sum(w for w, chosen in zip(weights, choices) if chosen)
        moment = sum(w * min(w,s) for w in weights)
        assert s * mean == moment >= s*sum(weights)-len(weights)*s*s/4
        checked += 1
    return checked


if __name__ == '__main__':
    print('Proper quotient pairs and clique-preserving pairs by host order')
    for order in range(1, 6):
        print(order, *test_quotients(order))
    print('Exact sampling cases', test_sampling())
