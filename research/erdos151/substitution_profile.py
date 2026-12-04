"""Degree- and path-conditioned star and unique-base caps for d=m-1."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations


def choices(t, e, ceiling):
    """Possible relaxed (twice charge, number of incident unique pages)."""
    result = set()
    for p in range(3):
        for r in range(3-p):
            closed = p+r
            for q in range([5, 2, 0][closed]+1):
                pair_contacts = []
                if closed == 2:
                    pair_contacts.append(p+2*r)
                if closed and q:
                    pair_contacts.append((2 if r else 1)+2)
                if q >= 3:
                    pair_contacts.append(4)
                if pair_contacts and e-t+max(pair_contacts) > ceiling:
                    continue
                result.add((2*closed+q, p+q))
    return result


def moment(t):
    return t*(t-1)//2


@lru_cache(None)
def upper_planes(costs):
    """Quadratic majorants of the tabulated costs at all possible degrees."""
    planes = set()
    for i,j,k in combinations(range(len(costs)), 3):
        c = 2*(Fraction(costs[k]-costs[j], k-j) - Fraction(costs[j]-costs[i], j-i))/(k-i)
        b = Fraction(costs[j]-costs[i], j-i) - c*Fraction(i+j-1, 2)
        a = costs[i] - b*i - c*moment(i)
        if all(a+b*t+c*moment(t) >= cost for t,cost in enumerate(costs)):
            planes.add((a,b,c))
    assert planes
    return planes


@lru_cache(None)
def table(n, m, e, book, charge_weight, unique_weight):
    d=m-1
    ceiling=(m*m-4*(n-m)+m-(d-1-4))//2
    costs=tuple(max(charge_weight*star+unique_weight*uni for star,uni in choices(t,e,ceiling))
                for t in range(book+1))
    return upper_planes(costs)


def combined(n,m,e,book,paths,charge_weight,unique_weight):
    """Upper bound on charge_weight*x+unique_weight*U, as an integer."""
    d=m-1
    planes=table(n,m,e,book,charge_weight,unique_weight)
    value=min(d*a+2*e*b+paths*c for a,b,c in planes)
    required=4*(n-d-1)-(d*m-2*e-d)
    return value//2-charge_weight*required

if __name__=='__main__':
 for e in range(57,63):
    print(e,[(M,combined(181,27,e,17,M,1,0),combined(181,27,e,17,M,0,1))
             for M in [260,280,300,320,340]],flush=True)
