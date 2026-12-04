"""Finite local checks for the analytic one-below-maximum charge bound."""
from itertools import combinations, product


def check():
    checked = 0
    for c, bound in enumerate((5, 2, 0)):
        for q in range(bound + 1):
            for groups in range(min(q, 2 - c) + 1):
                if (q == 0) != (groups == 0) or q == 5 and groups != 1:
                    continue
                assert q - 3 * groups >= 2 - 4 * (5 - 2 * c - q)
                checked += 1
    pairs = list(combinations(range(5), 2))
    triples = [tuple(pairs.index(e) for e in combinations(t, 2))
               for t in combinations(range(5), 3)]
    critical = 0
    for word in range(1 << 10):
        if any(all((word >> i & 1) == c for i in t)
               for t in triples for c in (0, 1)):
            continue
        # Each edge joins equal labels. Connectedness forces all labels equal.
        for labels in product(range(2), repeat=5):
            if all(not (word >> i & 1) or labels[x] == labels[y]
                   for i, (x, y) in enumerate(pairs)):
                assert len(set(labels)) == 1
        critical += 1
    assert critical == 12
    for vertices in (2, 3, 4):
        assert 2 * min(vertices + 2, 2 * (vertices * vertices // 4)) <= 3 * vertices
    print(f"{checked} charge rows and {critical} labeled critical five-cycles checked.")


if __name__ == '__main__':
    check()
