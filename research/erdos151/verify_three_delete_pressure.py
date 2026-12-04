"""Opposite-pair exclusions, retaining the ordinary runs of each component."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
from verify_repaired_orders import incidence_lower, shapes


@lru_cache(None)
def components(edge_limit, exception_limit):
    # Each record holds Q edges, path flag, exceptional edges, ordinary
    # path runs, vertices incident solely to exceptional edges, 3-runs,
    # forced vacant remotes (4-runs or unbroken cycles), and their roots.
    records = {(s,0,0,0,0,0,1,s) for s in (4,5) if s <= edge_limit}
    for path in (0,1):
        for exceptional in range(1-path,exception_limit+1):
            # Between consecutive exceptional edges are at most four ordinary
            # edges. The order of gaps is immaterial to these totals.
            for gaps in combinations_with_replacement(range(5), exceptional+path):
                size = exceptional+sum(gaps)
                if size > edge_limit or size < (1 if path else 4):
                    continue
                runs = len(gaps)-gaps.count(0)
                eligible = gaps.count(0) if exceptional else 0
                long = gaps.count(3)
                heavy = gaps.count(4)
                records.add((size,path,exceptional,runs,eligible,long,heavy,3*heavy))
    return tuple(sorted(records))


@lru_cache(None)
def profiles(edges, paths, exceptional):
    if edges == 0:
        return {(0,0,0,0,0)} if paths == exceptional == 0 else set()
    out = set()
    for size,flag,x,*signature in components(edges,exceptional):
        if flag > paths:
            continue
        for rest in profiles(edges-size,paths-flag,exceptional-x):
            out.add(tuple(a+b for a,b in zip(signature,rest)))
    return out


@lru_cache(None)
def page_bound(m,outside,e,x):
    K = m*m-4*outside-2*e-x
    old = incidence_lower(m,outside,e,x)
    if K > 12:
        return old,old
    best = None
    for H,w,j,X,p,b,r in shapes(m,K):
        U = p+b
        directed = 8*(outside-U-r-K+j-2*w)-m*(m-1)+2*e-(m-1)*H-b-w+6*X
        unordered = 4*(outside-U-r-K+j+X)-6*j-comb(m,2)+e-comb(b+j,2)
        for runs,eligible,long,heavy,heavy_roots in profiles(b,w,X):
            if heavy>H or long+heavy>H+eligible:
                continue
            long_at_isolates = max(0,long-eligible)
            locked = heavy+long_at_isolates
            locked_roots = heavy_roots+2*long_at_isolates
            internal = b-X-runs
            assert 0 <= locked_roots <= internal
            # Extra capacity at a vacant root is limited to nonclosed,
            # noninternal opposite ends. The expression is affine in h.
            vacancy = min((m-18)*(H-h)+h*(m-b-j+internal) for h in (locked,H))
            d = directed+3*internal+vacancy
            u = (unordered+6*locked+internal+comb(b+j,2)
                 -comb(b+j-internal,2))
            J = 2*outside-U+max(0,(d+5)//6,(u+1)//2)
            best = J if best is None else min(best,J)
    assert best is not None
    return old,max(old,best)


def check_word_signatures(max_edges=9, max_exceptions=4):
    """Obtain the same component records directly from binary edge words."""
    signatures = set()
    for n in range(1,max_edges+1):
        for word in product("oe", repeat=n):
            text = "".join(word)
            exceptional = text.count("e")
            if exceptional > max_exceptions:
                continue
            for path in (0,1):
                if not path and n < 4:
                    continue
                if not path and exceptional == 0:
                    if n <= 5:
                        signatures.add((n,0,0,0,0,0,1,n))
                    continue
                if not path:
                    pivot = text.index("e")
                    run_word = text[pivot+1:] + text[:pivot]
                else:
                    run_word = text
                lengths = list(map(len,run_word.split("e")))
                if max(lengths) > 4:
                    continue
                eligible = sum(a == b == "e" for a,b in zip(text,text[1:]))
                if path:
                    eligible += (text[0] == "e") + (text[-1] == "e")
                else:
                    eligible += text[0] == text[-1] == "e"
                runs = sum(k>0 for k in lengths)
                heavy = lengths.count(4)
                signatures.add((n,path,exceptional,runs,eligible,lengths.count(3),
                                heavy,3*heavy))
    assert signatures == set(components(max_edges,max_exceptions))


if __name__=="__main__":
    check_word_signatures()
    for e,x,expected in ((69,0,407),(70,1,446),(71,0,456),(72,0,468)):
        old,new = page_bound(29,174,e,x)
        assert new == expected
        print("204 vertices, link edges",e,"deficit",x,"old/new blocker floors",old,new)
