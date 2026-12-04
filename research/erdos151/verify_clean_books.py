"""Verify the two local substitutions and their correction at the 181-vertex row."""
from fractions import Fraction
from itertools import combinations


def check_exchange(closed):
    # Old endpoints a,b,c,t; clean y; closed or unique z; two-blocker w.
    # Any triangle involving these insertions needs at least two inserted
    # vertices or is a surviving old blocker. The fixed names exhaust the
    # possible old contacts of y and w in the closed case, and of y in the
    # distinct-unique-bases case.
    a,b,c,t,y,z,w=range(7)
    pairs=list(combinations(range(7),2))
    must={(a,b),(c,t),(a,y),(b,y),(a,w),(b,w),(c,w),(t,w),(c,z)}
    missing={(a,c),(a,t),(b,c),(b,t),(c,y),(t,y),(b,z)}
    if closed:
        # z is closed at c, so it also misses a, a nonneighbor of c.
        missing.add((a,z))
    else:
        must.add((t,z))
    free=sorted(set(pairs)-must-missing)
    survivors={b,t,y,z,w}
    tested=0
    for mask in range(1<<len(free)):
        edges=must|{p for i,p in enumerate(free) if mask>>i&1}
        def clique(subset):
            return all(q in edges for q in combinations(sorted(subset),2))
        if any(clique(four) for four in combinations(range(7),4)):
            continue
        assert not any(clique(triple) for triple in combinations(survivors,3))
        tested+=1
    return tested


if __name__=='__main__':
    tested=(check_exchange(True),check_exchange(False))
    assert all(tested)
    score=Fraction(135517713469,5019589575)
    eta=Fraction(1,40);rho=Fraction(3,1000)
    target=27+max(eta*(291-291)+rho*(9-10),
                  eta*(291-292)+rho*(9-9),
                  eta*(291-293)+rho*9)
    assert 2*rho<=eta and score-target==Fraction(154148509,200783583000)>0
    assert (24-17+1)//2 == 4
    assert score > 27-eta
    print('Admissible exchange completions',tested,'priority margin',score-target)
