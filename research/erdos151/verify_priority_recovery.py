"""A rational lower bound for a two-stage repair of random priorities."""
from fractions import Fraction
from functools import lru_cache

from verify_refined_obstruction import EDGES


@lru_cache(None)
def edge_bonus(h, a, b, cover, step=64, cutoff=8):
    """Unconditional extra retention from one edge, using disjoint time boxes.

    The first phase consists of labels below cutoff/step. A lower Riemann
    sum is sufficient. The central vertex has priority t, one endpoint z,
    and the other endpoint is earlier than z or between the cutoff and t.
    """
    c = Fraction(cutoff, step)
    above = Fraction(0)
    for i in range(cutoff, min(step, 3*cutoff)):
        tlo, thi = Fraction(i, step), Fraction(i+1, step)
        remaining = (1-thi)**(a+b-2) * (1-thi*thi)**(h-a-b+1)
        subtotal = Fraction(0)
        for j in range(1,cutoff):
            zlo=Fraction(j,step)
            alternatives = zlo+tlo-c
            for deg in (a,b):
                matching=max(0,(cover-deg+1)//2)
                blocked=1-(1-zlo*zlo)**matching
                subtotal += alternatives*blocked
        above += remaining*subtotal
    return above / step**2


def verify():
    n=27
    degrees = [sum(u==x or v==x for u,v in EDGES) for x in range(n)]
    bonus = sum(edge_bonus(len(EDGES), degrees[u], degrees[v], 11) for u,v in EDGES)
    base = Fraction(135517713469,5019589575)
    assert base+181*bonus > 27
    # Report a deliberately rounded DOWN rational with a short denominator.
    lo = (181*bonus*100000)//1
    assert base+Fraction(lo,100000)>27
    print(f'181 times the bonus is at least {lo}/100000, versus gap {27-base}.')


if __name__ == '__main__':
    verify()
