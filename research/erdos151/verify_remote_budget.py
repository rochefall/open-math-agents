"""Upper bounds on unique blockers from cycle exchanges and contact budgets."""
from functools import lru_cache


def signatures(m, budget):
    # Each tuple records vertices, unique edges, spent budget and eligible
    # remotes minus components that require such a remote.
    items={(1,0,0,0,0),(2,1,0,0,0)}  # closed isolated anchor, clean edge
    if budget: items.add((1,0,1,1,1))  # uncovered isolated vertex
    for k in (4,5):
        if k<=m: items.add((k,k,0,-1,-1))  # pure cycle
    for cycle in (False,True):
        # A broken cycle can be started at an exceptional edge. A path may
        # start at either type of edge. 'run=0' denotes an exceptional edge.
        if cycle:
            states={(1,0,0,0)} if budget>=1 else set()
        else:
            states={(0,1,0,0)} if budget>=1 else set()
            if budget>=2:states.add((1,0,1,0))
        for edges in range(1,m+1):
            for exceptions,run,balance,heavy in states:
                vertices=edges+(not cycle)
                cost=exceptions+(not cycle)
                if vertices<=m and cost<=budget and (not cycle or edges>=4):
                    # In a cycle the initial edge is exceptional. In a path
                    # a terminal exceptional edge has an eligible end.
                    items.add((vertices,edges,cost,balance+int(run==0),heavy))
            out=set()
            for exc,run,bal,heavy in states:
                if run<4:out.add((exc,run+1,bal-int(run==2),heavy-int(run==3)))
                if exc+1+(not cycle)<=budget:
                    out.add((exc+1,0,bal+int(run==0),heavy))
            states=out
    return items


def upper(m,K):
    # For given vertices, number of edges, and cost, only the greatest
    # remote capacity is needed.
    table=[{} for _ in range(m+1)]
    table[0][(0,0,0)]=0
    items=signatures(m,K)
    for n in range(m):
        for (b,cost,heavy),balance in table[n].items():
            for v,e,k,bal,h in items:
                if n+v<=m and cost+k<=K:
                    key=b+e,cost+k,heavy+h
                    current=table[n+v].get(key,-1000)
                    table[n+v][key]=max(current,balance+bal)
    return max(b for (b,c,h),bal in table[m].items() if c<=K and bal>=0 and h>=0)


def word_runs(m,K):
    # Independent small exhaustive check of the compressed component signatures.
    from itertools import product
    out={(1,0,0,0,0),(2,1,0,0,0)}
    if K:out.add((1,0,1,1,1))
    for cycle in (False,True):
        for size in range(1,m+1):
            if size+(not cycle)>m or (cycle and size<4):continue
            for labels in product('eq',repeat=size):
                text=''.join(labels)
                e=text.count('e')
                if e+(not cycle)>K:continue
                if cycle and not e:
                    if size<=5: out.add((size,size,0,-1,-1))
                    continue
                if cycle:
                    i=text.index('e');text=text[i:]+text[:i]
                runs=[len(t) for t in text.split('e') if t]
                if max(runs or [0])>4:continue
                Z=sum(a==b=='e' for a,b in zip(text,text[1:]))
                if cycle:Z+=int(text[0]==text[-1]=='e')
                else: Z+=int(text[0]=='e')+int(text[-1]=='e')
                out.add((size+(not cycle),size,e+(not cycle),Z-sum(r>=3 for r in runs),-sum(r>=4 for r in runs)))
    return out


if __name__=='__main__':
    for m in range(4,11):
        for k in range(5):
            assert word_runs(m,k)==signatures(m,k)
    for m in range(8,31):
        assert upper(m,0)<=m//2
        assert upper(m,1)<=(m+4)//2
    for m in range(8,18):
        for k in range(5):
            assert upper(m,k)<=(m+4*k)//2
    for m in range(22,29):
        print(m, [upper(m,k) for k in range(8)],flush=True)
