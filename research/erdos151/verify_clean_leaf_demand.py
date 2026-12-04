"""Integer bounds on excess blocker incidences in the pure-cycle cases."""
from itertools import product


def mixed_swap_check():
    # Negation of the forced all-new triangle. Vertices a,b and c,d span
    # the two disjoint blockers of w. Choose a,c as clean endpoints.
    # Their mates A,C may be the other endpoint of their own blocker,
    # or lie outside these four. No cross-mate across blockers is possible.
    for mate_a, mate_c in product(('b','A'),('d','C')):
        y, z, w = 'y','z','w'
        contact={y:{'a',mate_a}, z:{'c',mate_c}, w:set('abcd')}
        for yz,yw,zw in product((False,True),repeat=3):
            if yw and mate_a=='b' or zw and mate_c=='d':continue
            new_edges={(y,z):yz,(y,w):yw,(z,w):zw}
            for (i,j),edge in new_edges.items():
                assert not edge or not ((contact[i]&contact[j])-{'a','c'})
            if not all(new_edges.values()):
                assert not (yz and yw and zw)

    # With two pages using ab and the same anchor s, their opposite blockers
    # may share their other endpoints. The clean page of a misses all their
    # surviving contacts in either case. The two pages of ab are nonadjacent.
    for other in ('t','u'):
        contact={'w':{'a','b','s','t'},'W':{'a','b','s',other},'y':{'a','A'}}
        assert not ((contact['w'] & contact['y']) - {'a','s'})
        assert not ((contact['W'] & contact['y']) - {'a','s'})


def demand(m,n,U,g):
    p=U-g
    r=m-2*p-g-1
    outside=n-m-1
    low_and_high=outside-U-r
    R=m-2*p
    contacts=R*(m-1)-5*g-3*r
    leaf_capacity=p*(m-2)
    loss=r*(m-3)  # (m−1−2−1) incident pages, plus one possible second loss
    excess=max(0,(4*low_and_high-contacts-loss-leaf_capacity+3)//4)
    return p,r,excess,2*outside-U+excess


if __name__=='__main__':
    mixed_swap_check()
    expected={(15,4):(11,0,42,333),(15,5):(10,1,30,321),
              (14,4):(10,2,24,316),(14,5):(9,3,12,304)}
    for (U,g), row in expected.items():
        assert demand(27,181,U,g)==row
        print(f'U={U}, cycle={g}, clean={row[0]}, anchors={row[1]}, excess>={row[2]}, J>={row[3]}')
