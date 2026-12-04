"""Replay the maximum-bare-degree-two frontier and its 100-vertex residual cases."""
from itertools import product


def independence_lower(m):
    # Exact triangle Ramsey thresholds through 36 (only the first six matter).
    return sum(m >= threshold for threshold in (1, 3, 6, 9, 14, 18, 23, 28, 36))


def coarse_possible(n, m, r):
    if m < 4:
        return 4*(n-m) <= m*m+(r+2)*m
    for j,a in ((0,0),(1,0),(1,1)):
        for g in range(m+1):
            h = m*(m-1+j)+r*m+2*g-4*(n-m)-j*(m-4)-j*a
            if h < 0:
                continue
            e = h+(m-g)//2
            z = n-(r+1)*m-j*(1-a)
            P = m-independence_lower(m)-j*(1-a)
            if 2*z <= e*P+min(e,(m-g)**2//4):
                return True
    return False


def residual(n,m,r):
    feasible=[]
    for j,a in ((0,0),(1,0),(1,1)):
        for g in range(m+1):
            for leaves in range(g+1):
                h=m*(m-1+j)+r*m+g+leaves-4*(n-m)-j*(m-4)-j*a
                if h<0:
                    continue
                for e in range(h+(m-g)//2+1):
                    alpha=max(independence_lower(m),(m*m+m+2*e-1)//(m+2*e))
                    z=n-(r+1)*m-j*(1-a)
                    P=m-alpha-j*(1-a)
                    if 2*z <= e*P+min(e,(m-g)**2//4):
                        feasible.append((j,a,g,leaves,e,P,z))
    return feasible


def main():
    degree_two_limits=[2,5,8,12,16,20,25,30,36,42,49,56,64,72,81,90,100]
    for m,limit in enumerate(degree_two_limits,1):
        assert coarse_possible(limit,m,2)
        assert not coarse_possible(limit+1,m,2)
    failures=residual(100,17,2)
    assert failures == [(1,0,17,17,12,8,48),(1,1,17,17,11,9,49)]
    for j,a,g,leaves,e,P,z in failures:
        assert g==leaves==17 and 3*z>e*P
    improved=degree_two_limits[:-1]+[99]
    witness=[2,5,8,13,16,21,26,35,38,45,52,57,64,72,81,91,99]
    assert all(limit<=w for limit,w in zip(improved,witness))
    print('Maximum order per free-set size 1..17 for bare degree at most two:',improved)
    print('Excluded order-100 residual rows:',failures)
    assert not coarse_possible(106,18,1)
    print('Matching bound excludes m=18 and n=106.')

if __name__=='__main__':
    main()
