"""Cut bound in neighborhoods one vertex smaller than a maximum set."""
from functools import lru_cache


@lru_cache(None)
def substitution(n, m, d, e, book, deficit=0):
    assert d == m-1
    # Maximum T, with old center v still outside, seeing d-1 members of T.
    max_new_edges = (m*m - 4*(n-m) + m - (d-1-4))//2
    def twice_charge(t):
        minimum_pair = e-t+2
        if minimum_pair + 2 <= max_new_edges:
            return 5
        if minimum_pair <= max_new_edges:
            return 4
        return 2
    # Exact relaxed DP over the degree sum 2e in the old neighborhood.
    best = [0] + [-10000]*(2*e)
    for _ in range(d):
        best = [max(best[total-t] + twice_charge(t) for t in range(min(book,total)+1))
                for total in range(2*e+1)]
    required = 4*(n-d-1) - (d*m-deficit-2*e-d)
    return best[-1], 2*required

if __name__ == '__main__':
    for n,m in [(181,27),(180,27),(179,27),(170,26),(171,26)]:
        d=m-1
        valid=[]
        for e in range(80):
            bound,need=substitution(n,m,d,e,17)
            if bound>=need:valid.append((e,(bound-need)//2))
        print(n, m, valid[-5:],flush=True)
