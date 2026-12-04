"""Size guarantees for unsplittable K4-free graphs via two comparison graphs."""
from math import inf

# Published lower bounds for e(3,m,w) in Goedgebeur and Radziszowski,
# Tables 5 and 7--11. An infinite entry is a reported Ramsey upper bound.
EDGES = {
    10: dict(zip(range(37,42),(128,139,151,161,inf))),
    11: dict(zip(range(45,51),(182,195,209,222,237,inf))),
    12: dict(zip(range(53,60),(241,255,269,283,299,316,inf))),
    13: dict(zip(range(61,69),(303,319,334,350,365,381,398,inf))),
    14: dict(zip(range(70,78),(381,398,415,432,449,468,486,inf))),
    15: dict(zip(range(81,88),(497,515,533,552,572,592,inf))),
}
# For m=10 the w=41 upper bound is Angeltveit's Theorem 1.1.
SMALL = {2:3,3:6,4:9,5:14,6:18,7:23,8:28}


def gap(n,m,w):
    # If the core has fewer than cmin members, eight neighbors can be
    # extended by a free (m-7)-set outside the core.
    cmin=max(21,n-8*(m-8)-SMALL[m-7]+1)
    # If there are enough surviving core vertices to fill U, all of U
    # saves six degree units even without counting any deleted neighbor.
    minimum=6*w
    for z in range(2,m-2):
        boundary=8*z-2*(z-1)-2*((z-2)**2//4)
        minimum=min(minimum,6*max(0,cmin-z)+max(0,boundary))
    return 4*EDGES[m][w]+minimum-2*(m-1)*w


if __name__ == '__main__':
    previous=33  # the certified nonsplitting base case
    for m,table in EDGES.items():
        eligible=[]
        for w in table:
            if w<previous:continue
            n=w+m-3
            if gap(n,m,w)>0:eligible.append((n,w,gap(n,m,w)))
        previous,w,margin=min(eligible)
        print(f'm={m} n={previous} w={w} excess={margin}')
