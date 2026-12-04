"""Check the local coloring extension and the degrees of the published templates.

Pass paths to the red DIMACS files from Coniglio et al.'s certificate table.
With no paths, only the complete small coloring check runs.
"""
from itertools import combinations, product
from math import comb
from pathlib import Path
import re
import sys


def check_spokes():
    pairs = list(combinations(range(4), 2))
    checked = 0
    # -1 denotes a nonedge; 0 and 1 are the assigned colors.
    for colors in product((-1, 0, 1), repeat=len(pairs)):
        if -1 not in colors:
            continue
        assert any(all(c == -1 or not (bits[i] == bits[j] == c)
                       for (i, j), c in zip(pairs, colors))
                   for bits in product((0, 1), repeat=4))
        checked += 1
    assert checked == 3**6 - 2**6
    print(checked, 'noncomplete colored four-vertex rims extend.')


def certificate(path):
    expected = re.fullmatch(r'R_3_(\d+)_graphSize_(\d+)\.clq', path.name)
    if expected is None:
        raise ValueError(f'Unexpected certificate name: {path.name}')
    threshold, n = map(int, expected.groups())
    lines = path.read_text().splitlines()
    p, kind, order, count = lines[0].split()
    assert p == 'p' and kind == 'edge' and int(order) == n
    full = (1 << n) - 1
    rows = [full ^ (1 << v) for v in range(n)]
    assert len(lines) - 1 == int(count)
    for line in lines[1:]:
        tag, a, b = line.split()
        u, v = int(a) - 1, int(b) - 1
        assert tag == 'e' and 0 <= u < n and 0 <= v < n and u != v
        assert rows[u] & (1 << v)
        rows[u] ^= 1 << v
        rows[v] ^= 1 << u
    degree = bin(rows[0]).count('1')
    assert all(bin(row).count('1') == degree for row in rows)
    assert sum(bin(row).count('1') for row in rows) == 2*(comb(n, 2)-int(count))
    assert all(not (row & rows[v]) for u, row in enumerate(rows)
               for v in range(u) if row & (1 << v))
    return n, threshold - 1, degree


if __name__ == '__main__':
    check_spokes()
    data = sorted(certificate(Path(s)) for s in sys.argv[1:])
    if data:
        print('order, published independence upper bound, verified regular degree')
        for item in data:
            print(*item)
        print('templates attaining degree = published bound:',
              sum(r == k for n, k, r in data), 'of', len(data))
