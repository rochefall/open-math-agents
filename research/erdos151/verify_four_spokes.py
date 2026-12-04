"""Exhaust the five-neighbor rims in the four-deletion extension."""
from collections import Counter
from itertools import combinations, product

def check():
    # Vertex 0 is the auxiliary vertex, while 1..4 are actual neighbors.
    pairs = list(combinations(range(5), 2))
    triples = list(combinations(range(5), 3))
    failures = Counter()
    good = 0
    for colors in product(range(3), repeat=10):
        # 0 denotes absent; 1 and 2 are the two edge colors.
        edge = dict(zip(pairs, colors))
        if any(edge[a,b] and edge[a,c] and edge[b,c] for a,b,c in triples if a):
            continue
        if any(edge[a,b] and edge[a,b] == edge[a,c] == edge[b,c] for a,b,c in triples):
            continue
        if any(all(not color or not (spokes[i] == spokes[j] == color)
                   for (i,j),color in edge.items()) for spokes in product((1,2),repeat=5)):
            good += 1
            continue
        neighbors = sum(bool(edge[0,i]) for i in range(1,5))
        degrees = tuple(sorted(sum(bool(edge[tuple(sorted((i,j)))])
                                   for j in range(1,5) if j != i) for i in range(1,5)))
        failures[neighbors,degrees] += 1
    assert failures == {(4,(1,1,1,1)):6,(4,(1,1,2,2)):72,(4,(2,2,2,2)):48}
    print('Extensible labeled colored rims:',good)
    print('Nonextensible rims:', sorted(failures.items()))

if __name__ == '__main__':
    check()
