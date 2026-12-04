"""Affine index for the three-vertex deletion bound, retaining aggregate run lengths."""
from functools import lru_cache
from math import comb
from verify_repaired_orders import incidence_lower, shapes
from verify_rooted_index import lower_J

@lru_cache(None)
def runs(b,w,X,H):
    # P positive ordinary path runs, c ordinary-only cycles (length 4 or 5).
    records=set()
    for P in range(w+X+1):
        for c in range(H+1):
            for c5 in range(c+1):
                for n4 in range(min(P,H-c)+1):
                    for n3 in range(P-n4+1):
                        eligible=w+X-P
                        if c+n3+n4 > H+eligible:
                            continue
                        n2=b-X-P-3*n4-2*n3-4*c-c5
                        if 0<=n2<=P-n3-n4:
                            locked=c+n4+max(0,n3-eligible)
                            internal=b-X-P
                            records.add((locked,internal))
    return records

@lru_cache(None)
def affine_forms(m,K):
    all_rows=set()
    for H,w,j,X,p,b,r in shapes(m,K):
        U=p+b
        for locked,F in runs(b,w,X,H):
            vacancy=min((m-18)*(H-h)+h*(m-b-j+F) for h in (locked,H))
            d=8*(-U-r-K+j-2*w)-m*(m-1)-(m-1)*H-b-w+6*X+3*F+vacancy-6*U
            u=4*(-U-r-K+j+X)-6*j-comb(m,2)-comb(b+j-F,2)+6*locked+F-2*U
            all_rows.add((-U,d,u))
    front=[]
    for row in sorted(all_rows):
        if not any(a<=row[1] and b<=row[2] for _,a,b in front):
            front.append(row)
    return front

@lru_cache(None)
def bound(m,O,e,x):
    K=m*m-2*e-x-4*O
    old=incidence_lower(m,O,e,x)
    if K<=18:old=max(old,lower_J(m,O,e,x))
    if K>16:return old
    new=2*O+min(max(h,(8*O+2*e+d+5)//6,(4*O+e+u+1)//2)
                for h,d,u in affine_forms(m,K))
    return max(new,old)
if __name__=='__main__':
    for e,x in ((72,0),(71,0),(70,1),(69,0),(68,0),(67,1),(66,3),(65,4),(64,5)):
        print(e,x,bound(29,174,e,x),flush=True)
