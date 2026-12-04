"""Precompute the four affine lower bounds of verify_rooted_pages.lower_J."""
from functools import lru_cache


@lru_cache(None)
def forms(m, K):
    # Store affine bounds for J-2*outside. In each family, at fixed
    # (uncovered, exceptional counts), all queries have identical slopes.
    rows = set()
    for j in range(min(K, m)+1):
        for w in range(j+1):
            H = j-w
            opposite_pairs = H*(2*m-H-1)//2
            for X in range(K-j+1):
                for p in range((m-j)//2+1):
                    for b in range(m-2*p-j+1):
                        r = m-2*p-j-b
                        if X > b or w > b or b and not (w or H or X):
                            continue
                        if b > 4*X+3*w+5*H:
                            continue
                        U = p+b
                        first = ((m-4)*p-4*r+(m-8)*b-(m-4)*w
                                 -10*(K-j)+2*X-min(16*j,6*H)-8*U)
                        const = 4*(-U-r-K+j)-m*(m-1)//2-4*U
                        double = min(-h*(2*m-h-1)//2+h*(b-w)-6*(H-h)
                                     + min(0,h-3)*(2*w+H-h) for h in range(H+1))
                        second = const-b-3*w+double
                        if m-H >= 10:
                            second = max(second, const-8*w-opposite_pairs-2*(b+w))
                        third = (8*(-U-r-K+j-2*w)-m*(m-1)-(m-1)*H-b-w+6*X-6*U)
                        rows.add((-U, first, second, third))
    # Lexicographic ordering lets the first component be omitted from
    # the comparison with previous nondominated forms.
    best = []
    for row in sorted(rows):
        _,a,b,c=row
        if not any(x<=a and y<=b and z<=c for _,x,y,z in best):
            best.append(row)
    return best


def lower_J(m, outside, edges, deficit):
    budget = m*m-deficit-2*edges-4*outside
    return 2*outside+min(max(U, (a-2*edges-2*deficit+7)//8,
                             (b+4*outside+edges+3)//4,
                             (c+8*outside+2*edges+5)//6)
                         for U,a,b,c in forms(m,budget))


if __name__ == '__main__':
    from verify_rooted_pages import lower_J as direct
    for m, outside in ((27,153),(28,165),(29,175)):
        for K in range(8):
            for x in (0,1,2,3):
                e=(m*m-4*outside-K-x)//2
                if m*m-4*outside-2*e-x != K:
                    continue
                assert lower_J(m,outside,e,x) == direct(m,outside,e,x)
    print('Indexed rooted-page bounds agree across all 48 test rows.')
