from fixed_b168 import *
from columns168 import columns,det
from itertools import combinations
def even_secants(R,F,b):
    p=len(R.gens())-7
    a,c,d,f,h,v,u=R.gens()[:1]+R.gens()[1+p:]
    l=a/3
    B=2*b-6*l*l
    D=2*d+B*B/4
    H=-(B**3+2*B*D)/7
    W=[a**0,0*a,B,0*a,D,0*a,H]
    from math import comb
    ref=root([sum(comb(6-i,k-i)*l**(k-i)*W[i] for i in range(k+1))for k in range(7)],6)
    assert ref[1]==a and ref[2]==b and ref[4]==d
    vals=list(R.gens());cols=[]
    for k,g in [(1,ref[3]),(3,ref[5]),(4,ref[6]),(5,0*a),(6,-2*l**13)]:
        k+=p
        pivot=vals[k]-g;vals[k]=g
        FF=[p.compose(*vals)for p in F]
        col=[(p-q)//pivot for p,q in zip(F,FF)]
        assert all(p-q==r*pivot for p,q,r in zip(F,FF,col))
        cols.append(col)
        F=FF
    assert not any(F)
    return det(cols)
def augmented(B=1,cut=9):
    R,F,allrows=fixed(B)
    a,c,d,f,h,v,u=R.gens()
    b=B*a*a
    sub=lambda p:p.compose(a,b,c,d,f,h,v,u,0*a)
    *_,M,aa=columns(True)
    M=[tuple(map(sub,row))for row in M[:8]]
    J=[det([M[0],M[1],M[i],M[k]]) for i,k in combinations(range(2,8),2) if i+k<=cut]
    J.append(even_secants(R,F[:5],b))
    return R,F+J,allrows

