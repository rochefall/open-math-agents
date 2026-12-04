"""Verify the star construction for removing bare edges and the finite range."""
from itertools import combinations
from verify_page_saturation import candidates


def bits(vertices):
    return sum(1 << v for v in vertices)


def graph_obstructions(order, edges):
    neighbors = [0] * order
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    bare = [(a, b) for a, b in edges if not neighbors[a] & neighbors[b]]
    triangles = [bits(triple) for triple in combinations(range(order), 3)
                 if all(edge in edges for edge in combinations(triple, 2))]
    has_four = any(all(edge in edges for edge in combinations(group, 2))
                   for group in combinations(range(order), 4))
    return bare, triangles, has_four


def packing(order, forbidden):
    return max(bin(mask).count("1") for mask in range(1 << order)
               if all(mask & block != block for block in forbidden))


def check_star_construction():
    hosts = 0
    completions = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = {pair for i, pair in enumerate(pairs) if code >> i & 1}
            bare, triangles, has_four = graph_obstructions(n, edges)
            if has_four:
                continue
            hosts += 1
            optimum = packing(n, triangles + list(map(bits, bare)))
            # A choice of endpoint for every bare edge is a cover with
            # nonempty owned stars. Check every choice, including nonminimal covers.
            for assignment in range(1 << len(bare)):
                stars = {}
                for i, pair in enumerate(bare):
                    owner = pair[(assignment >> i) & 1]
                    stars.setdefault(owner, set()).update(pair)
                augmented = set(edges)
                for witness, ends in enumerate(stars.values(), n):
                    augmented.update((x, witness) for x in ends)
                order = n + len(stars)
                left, new_triangles, four = graph_obstructions(order, augmented)
                assert not left and not four
                assert packing(order, new_triangles) == optimum + len(stars)
                completions += 1
    print(f"Star construction verified on {hosts} hosts, {completions} endpoint assignments.")


# Entry m is an order of a triangle-free graph with independence number at
# most m. The entries at 20,21,22 use Wu et al.; the other nontrivial
# entries use the published small Ramsey values or the Furini certificates.
witness = [0, 2, 5, 8, 13, 16, 21, 26, 35, 38, 45, 48, 57, 63,
           72, 78, 91, 97, 105, 110, 121, 130, 136, 150, 159, 162]


def check_range():
    # A counterexample of order <=162 has 1<=m<=24 by restricting the last
    # witness. Empty hosts are trivial. Its order is at least witness[m]+1.
    # All maxima are obtained by testing the whole coarse range; no
    # monotonicity of the more detailed candidate constraints is needed.
    maxima = []
    for m in range(1, 26):
        maximum = m
        for n in range(m + 1, m + m*m//4 + 1):
            if m < 4 or any(candidates(n, m)):
                maximum = n
        maxima.append(maximum)
        if m < 25:
            assert maximum <= witness[m]
    assert witness[25] == 162
    # The same test works on a subset with no ambient bare edges.
    for n in range(2, 160):
        # m=0 only occurs on an empty region; H(1)=1 is handled directly.
        upper_h = next(m for m, order in enumerate(witness) if order >= n)
        assert all(maxima[m-1] < n-1 for m in range(1,upper_h))
    matching_witness = list(witness)
    matching_witness[15], matching_witness[17] = 81, 99
    assert all(4*(matching_witness[m]+1) > m*m+6*m+4 for m in range(1,18))
    assert matching_witness[18] == 105
    print("Verified the matching case through 105 vertices.")
    print("Largest eligible orders for triangle-free-set sizes 1 through 25:", maxima)
    print("Verified all orders through 162, and through 159 after deleting one bare-edge center.")


if __name__ == "__main__":
    check_range()
    check_star_construction()
