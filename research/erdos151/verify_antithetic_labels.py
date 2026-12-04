"""Enumerate uniform order types of antithetic labels and check residual edge covariances."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb


def verify(n,edges,protected,matching):
    adj=[set() for _ in range(n)]
    bare=[set() for _ in range(n)]
    used={i for a in matching for i in a}
    for a,b in edges:
        adj[a].add(b);adj[b].add(a)
    for a,b in protected:
        bare[a].add(b);bare[b].add(a)
        assert b in adj[a] and not adj[a]&adj[b]
    for a,b in matching:assert (a,b) in protected
    assert len(used)==2*len(matching)
    groups=[(a,b) for a,b in matching]+[(v,) for v in range(n) if v not in used]
    k=len(groups); counts=[0]*n; paircount={e:0 for e in protected if e not in matching}
    g_relevant=[sorted(adj[v]-bare[v]) for v in range(n)]
    blockers=[[(i,j) for i,j in combinations(g_relevant[v],2) if j in adj[i]] for v in range(n)]
    denom=0
    for perm in permutations(range(1,k+1)):
        for signs in range(1<<k):
            priority=[0]*n
            for i,group in enumerate(groups):
                sign=1 if (signs>>i)&1 else -1
                priority[group[0]]=sign*perm[i]
                if len(group)==2: priority[group[1]]=-sign*perm[i]
            retained=[(v not in used or priority[v]<0) and not any(max(priority[i],priority[j])<priority[v] for i,j in blockers[v]) for v in range(n)]
            for v in range(n):counts[v]+=retained[v]
            for a,b in paircount:paircount[a,b]+=retained[a] and retained[b]
            denom+=1
    for v in range(n):
        D=len(g_relevant[v]);exact=F(0)
        for j in range(D+1):
            ij=sum(not any(a in T and b in T for a,b in blockers[v]) for T in combinations(g_relevant[v],j))
            coeff=F(1,(D+1)*comb(D,j))
            if v in used: coeff*=F(sum(comb(D+1,h) for h in range(j+1,D+2)),2**(D+1))
            exact+=ij*coeff
        assert exact==F(counts[v],denom)
    strict=0
    for (a,b),occ in paircount.items():
        assert occ*denom<=counts[a]*counts[b]
        strict+=occ*denom<counts[a]*counts[b]
    return denom,strict


if __name__=='__main__':
    graphs=models=states=strict=0
    for n in range(1,5):
        pairs=list(combinations(range(n),2))
        for g in range(1<<len(pairs)):
            edges=[e for i,e in enumerate(pairs) if (g>>i)&1]
            if n==4 and len(edges)==6:continue
            graphs+=1
            bare=[(a,b) for a,b in edges if not any(tuple(sorted((a,x))) in edges and tuple(sorted((b,x))) in edges for x in range(n))]
            for f in range(1<<len(bare)):
                E=[e for i,e in enumerate(bare) if (f>>i)&1]
                if max([0]+[sum(v in e for e in E) for v in range(n)])>3:continue
                for j in range(1<<len(E)):
                    M=[e for i,e in enumerate(E) if (j>>i)&1]
                    if len({v for e in M for v in e})!=2*len(M):continue
                    s,h=verify(n,edges,E,M);states+=s;strict+=h;models+=1
    print('all hosts through four, models, signed permutations, strict covariances:',graphs,models,states,strict)
    main=[(0,1),(2,3),(0,2),(0,4),(2,4),(1,3),(1,5),(3,5)]
    for extra in ([],[(0,6),(1,7)]):
        s,h=verify(6+len(extra),main+extra,[(0,1),(2,3)]+extra,[(2,3)]+extra)
        assert h>0
        print('two interacting supported triangles, vertices, states, strict residual edges:',6+len(extra),s,h)
