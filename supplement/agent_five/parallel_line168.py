"""24 necessary equations for the first finite parallel branch of MF-01.
The common polynomial ring has coordinates a,b,c,d,f,h,v,u,g. No division
by b-dependent expressions is used here.  See PARALLEL168_LINE.md.
"""
from parallel168 import *
from columns168 import det
from itertools import combinations
from recurrence168 import recover
indices=[(0,1,i,15) for i in range(2,8)]+[
    (0,1,i,k) for i,k in combinations(range(2,8),2) if i+k<=9]
assert len(indices)==15
ws=(1,3,4,5,6,7,13,19)


@lru_cache(None)
def mats():
    R,W,H,G,j,high,M,aa=columns(True)
    a,b,c,d,f,h,v,u,g=R.gens()
    I=a**0
    O=I*0
    B=root(H,8)
    q=B[1]/2
    r=(B[2]-q*q)/2
    s=(B[3]-2*q*r)/2
    ca=B[2]+q*B[1]+r
    cb=B[3]+q*B[2]+s+B[1]*r
    line=(O,j[1]*ca-j[0]*(cb-q*ca),-(j[1]+q*j[0]),j[0])
    # Substitute actual high coefficients, without introducing gamma denominators.
    P=raw()
    X=P[4]
    assert (G[22]-ca*G[20])==X[0]
    assert G[23]-cb*G[20]-q*X[0]==X[1]
    assert sum(k*t for k,t in zip(line,[g,G[20],G[22],G[23]]))==P[-3]
    return M+[line]


def baseline(a,b,d):
    L=a/3
    D2=(a*a+2*b)-15*L*L
    C3=(20*L**3+4*D2*L-2*a*b)/2
    D4=2*d+2*a*C3+b*b-15*L**4-6*D2*L*L
    D6=-(D2**3+2*D2*D4)/7
    F5=(6*L**5+4*D2*L**3+2*D4*L-2*a*d-2*b*C3)/2
    H6=(L**6+D2*L**4+D4*L**2+D6-2*a*F5-2*b*d-C3**2)/2
    return [C3,F5,H6,0*a,-2*L**13]


def secants():
    R,F,*_=raw()
    a,b,c,d,f,h,v,u,g=R.gens()
    variables=list(R.gens())
    cols=[]
    rows=[F[i] for i in (0,1,2,4,5)]
    for i,val in zip((2,4,5,6,7),baseline(a,b,d)):
        variables[i]=val
        new=[z.compose(*variables) for z in rows]
        fac=R.gens()[i]-val
        col=[(x-y)//fac for x,y in zip(rows,new)]
        assert all(w*fac==x-y for x,y,w in zip(rows,new,col))
        cols.append(col)
        rows=new
    assert not any(rows)
    return cols


def inputs():
    R,F,j,e,q,A,B,C=raw()
    T=nmod_mpoly_ctx.get(tuple("acdfhvug"),13)
    a,c,d,f,h,v,u,g=T.gens()
    def subst(p):return p.compose(a,a*a,c,d,f,h,v,u,g)
    M=[tuple(map(subst,row))for row in mats()]
    S=list(map(subst,F+[A,B]))
    S.extend(det([M[i]for i in t]) for t in indices)
    S.append(det([tuple(map(subst,row))for row in secants()]))
    assert len(S)==24
    return T,S

