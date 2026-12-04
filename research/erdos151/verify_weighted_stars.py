"""Exact 205-vertex maximum-link repair, using fixed rational dual directions."""
from fractions import Fraction
from functools import lru_cache
import json
from math import lcm
from pathlib import Path

from verify_conditioned_links import balanced_pairs, maximum_pairs, choose, counts
from verify_forest_repair import cover_credit, integrated_power, multiply, weight_vectors
from verify_rooted_index import lower_J

def weighted_recurrence(weights):
    """The conditioned-link recurrence with fixed nonnegative root weights."""
    @lru_cache(None)
    def deletion_choices(root_order, order, edges, degree_cap):
        """Collect the feasible degree and exterior-edge branches before conditioning."""
        result = []
        minimum = (2 * edges + order - 1) // order
        for degree in range(minimum, min(degree_cap, order - 1, edges) + 1):
            outside = order - degree - 1
            without_center = counts(order - 1, edges - degree, degree)
            if without_center is None:
                continue
            low = max(0, edges - degree - degree * outside)
            high = min(edges - degree, outside * outside // 4, outside * degree - (edges - degree))
            for exterior_edges in range(low, high + 1):
                exterior = counts(outside, exterior_edges, degree)
                if exterior is None:
                    continue
                left_sum = edges - exterior_edges
                right_sum = edges - degree + exterior_edges
                if not (degree <= left_sum <= degree**2 and 0 <= right_sum <= outside * degree):
                    continue
                central_pairs = choose(degree, 2)
                least_paths = (central_pairs + balanced_pairs(degree, left_sum)
                               + balanced_pairs(outside, right_sum))
                most_paths = (central_pairs + maximum_pairs(degree, left_sum, degree, 1)
                              + maximum_pairs(outside, right_sum, degree))
                removed_paths = central_pairs + left_sum - degree
                exterior_weight = sum(weights[j + 1] * x for j, x in enumerate(exterior))
                other_sizes = sum(weights[j] * x for j, x in enumerate(without_center)
                                  if j not in (3, 4))
                other_sizes += sum(weights[j + 1] * x for j, x in enumerate(exterior)
                                   if j + 1 not in (3, 4))
                ordinary_quartets = (without_center[4] if len(without_center) > 4 else 0)
                ordinary_quartets += exterior[3] if len(exterior) > 3 else 0
                whole = counts(order, edges, degree)
                if whole is not None and len(whole) > 4:
                    ordinary_quartets = max(ordinary_quartets, whole[4])
                result.append((degree, least_paths, most_paths, removed_paths,
                               exterior_weight, other_sizes, ordinary_quartets))
        return result
    
    
    @lru_cache(None)
    def conditioned_weight(root_order, order, edges, degree_cap, paths):
        """Integer lower bound on the root-weighted independence polynomial.
    
        The root weights stay fixed as vertices are deleted. None means the
        parameters have been excluded, not that a numerical bound was omitted.
        """
        if edges < 0 or edges > order * order // 4 or 2 * edges > order * degree_cap:
            return None
        if edges == 0:
            return (sum(choose(order, i) * weights[i] for i in range(order + 1))
                    if paths == 0 else None)
        if not (balanced_pairs(order, 2 * edges) <= paths
                <= maximum_pairs(order, 2 * edges, degree_cap)):
            return None
        best = None
        for (degree, low, high, removed, exterior_weight,
             other_sizes, quartet_bound) in deletion_choices(root_order, order, edges, degree_cap):
            if not low <= paths <= high:
                continue
            child = conditioned_weight(root_order, order - 1, edges - degree, degree,
                                       paths - removed)
            if child is None:
                continue
            if order >= 3:
                triples = choose(order, 3) - (order - 2) * edges + paths
                other_sizes += weights[3] * triples
            if order >= 4:
                const = choose(order, 4) - choose(order - 2, 2) * edges + choose(edges, 2)
                twice_cycles = balanced_pairs(choose(order, 2) - edges, paths)
                # g(t)/binom(t,2) = 2(3d-7-4t)/3 for t>=2, minimized at max degree.
                six_quartets = (6 * const + 2 * (3 * order - 7 - 4 * degree) * paths
                                + 3 * twice_cycles)
                quartet_bound = max(quartet_bound, (six_quartets + 5) // 6)
                other_sizes += weights[4] * quartet_bound
            candidate = max(child + exterior_weight, other_sizes)
            best = candidate if best is None else min(best, candidate)
        return best
    return conditioned_weight

@lru_cache(None)
def upper_counts(order, edges, cap):
    """Coordinatewise upper counts by deletion at a maximum-degree vertex."""
    if edges < 0 or edges > order*order//4 or 2*edges > order*cap:
        return None
    if not edges:
        return tuple(choose(order,s) for s in range(order+1))
    best = None
    for k in range((2*edges+order-1)//order, min(edges,order-1,cap)+1):
        left = upper_counts(order-1, edges-k, k)
        if left is None:
            continue
        r = order-k-1
        for f in range(max(0,edges-k-k*r), min(edges-k,r*r//4,r*k-edges+k)+1):
            if edges-f > k*k:
                continue
            right = upper_counts(r,f,k)
            if right is None:
                continue
            row = tuple((left[s] if s<order else 0) + (right[s-1] if 0<s<=r+1 else 0)
                        for s in range(order+1))
            best = row if best is None else tuple(map(max, best, row))
    return best


@lru_cache(None)
def additional_book_weight(d,s,q):
    """One orientation, per additional page, before dividing by the leaf count."""
    # (1-z^2)^(q-1) [1-(1-z+z^2)^16], integrated with P(d,s,j).
    coeff = [1]
    for _ in range(16):
        coeff = multiply(coeff,[1,-1,1])
    coeff = [1-coeff[0]]+[-x for x in coeff[1:]]
    for _ in range(q-1):
        coeff = multiply(coeff,[1,0,-1])
    return sum((x*integrated_power(d,s,j) for j,x in enumerate(coeff) if x),
               Fraction(0))/32


def deficit_loss(d,e,cap,q,marked):
    """Upper loss per host degree deficit from using a common cover parameter."""
    cost = Fraction(0)
    if q == 11:
        return cost
    credits = []
    previous = 0
    for pair in marked:
        previous = pair-previous
        credits.append(previous)
    for k in range(1,min(q,cap+1)):
        upper = upper_counts(d-1,e-k,cap)
        if upper is None:
            continue
        for deficit in (1,2):
            h = max(0,min(q,max(11,13-deficit))-k)
            loss = sum(a*max(Fraction(0),c*(q-k)-cover_credit(d,s,h))/deficit
                       for s,(c,a) in enumerate(zip(credits,upper)) if s<d and a)
            cost = max(cost,loss)
    return cost


def columns(d,e,cap,q,marked,low_paths,high_paths):
    """Relaxed vertex types and their exact degree-marked plus book costs."""
    rows = []
    for k in range(cap+1):
        r = d-k-1
        low = max(0,e-k-k*min(r,cap-1),e-k*cap)
        high = min(e-k,r*r//4,cap*r-e+k)
        for f in range(low,high+1):
            if upper_counts(r,f,cap) is None:
                continue
            a, b, z = e-f, e-k+f, choose(k,2)
            if not k <= a <= k*cap or not 0 <= b <= r*cap:
                continue
            min_m = z+balanced_pairs(k,a)+balanced_pairs(r,b)
            max_m = z+maximum_pairs(k,a,cap,1)+maximum_pairs(r,b,cap)
            if min_m > high_paths or max_m < low_paths:
                continue
            profile = counts(r,f,cap)
            if profile is None:
                continue
            cost = k*sum(x*w for x,w in zip(profile,marked[1:]))
            rate = sum(ways*additional_book_weight(d,j+1,q)/(j+1)
                       for j,ways in enumerate(profile) if ways and k)
            for mass in {0,min(16*k,70-max(k,13))}:
                rows.append(((k,z,f,mass),cost+mass*rate))
    return rows


def page_points(e):
    """All deficit values at a 29-neighbor root, with guaranteed page mass."""
    result = []
    for x in range(142-2*e):  # 29^2-4*175=141
        budget = 141-2*e-x
        J = 350-min(e,(29+4*budget)//2,29)
        if budget <= 18:
            J = max(J, lower_J(29,175,e,x))
        result.append((x,J,max(0,2*J-9*x)))
    return result


def checked_moments(e, bands):
    d,n = 29,205
    q = 13 if e>=65 else 12 if e>=63 else 11
    cap = d-(350+e+29)//30
    ordinary, marked = weight_vectors(d,e,q)
    den = lcm(*(w.denominator for w in ordinary))
    weights = tuple(int(w*den) for w in ordinary)
    refined = weighted_recurrence(weights)
    profile = counts(d,e,cap)
    raw = sum(c*w for c,w in zip(profile,weights))
    loss = deficit_loss(d,e,cap,q,marked)
    points = page_points(e)
    covered = set()
    minimum = None
    for low,high,directions in bands:
        rows = columns(d,e,cap,q,marked,low,high)
        if not rows:
            covered.update(range(low,high+1))
            continue
        assert directions
        planes = []
        for direction in directions:
            slope = tuple(Fraction(t,10**10) for t in direction)
            intercept = min(cost-sum(a*b for a,b in zip(col,slope)) for col,cost in rows)
            planes.append((d*intercept+2*e*slope[0]+(d-2)*e*slope[2],
                           slope[1]-2*slope[2],slope[3]))
        for M in range(low,high+1):
            targets = []
            for x,J,mass in points:
                bonus = max(a+b*M+c*mass for a,b,c in planes)-loss*x
                targets.append((29+Fraction(3,25)*x+Fraction(9,500)*(M-J)-n*bonus,x,J))
            target,x,J = max(targets)
            triples = choose(d,3)-(d-2)*e+M
            score = raw+weights[3]*max(0,triples-profile[3])
            if n*score<=den*target:
                exact = refined(d,d,e,cap,M)
                if exact is None:
                    covered.add(M)
                    continue
                score = max(score,exact)
            margin = Fraction(n*score,den)-target
            assert isinstance(margin,Fraction)
            assert margin>0,(e,M,x,J,margin)
            row = (margin,e,M,x,J)
            minimum = row if minimum is None else min(minimum,row)
            covered.add(M)
    return covered, minimum


def verify(first=59,last=70):
    directions = json.loads(Path(__file__).with_name('star_directions_205.json').read_text())
    certified = {}
    minimum = None
    for e in range(first,last+1):
        certified[e], row = checked_moments(e,directions[str(e)])
        if row is not None:
            minimum = row if minimum is None else min(minimum,row)
        print('weighted stars',e,len(certified[e]),'minimum',row,flush=True)
    return certified, minimum

if __name__ == '__main__':
    import sys
    verify(*(int(v) for v in sys.argv[1:]))
