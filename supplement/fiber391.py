"""Small exact row spaces for the finite projection (a,b,d)."""
from math import comb
from itertools import product
from functools import lru_cache
from flint import nmod_mat,nmod_mpoly_ctx,ctx
from lastgate import forms
if not __debug__: raise RuntimeError('enable assertions')
ctx.threads=1
weights=(3,5,6,7,13)
R=nmod_mpoly_ctx.get(tuple('cfhvu'),13)
c,f,h,v,u=R.gens()
def inputs():
    O=c*0;I=O+1
    W=[I,O,O,2*c,O,2*f,c*c+2*h,v]
    P=W+[O]*5+[-u*x for x in W]+[O]*12
    F,L,j,e,Q=forms(P)
    gamma=-F.pop(19)
    assert tuple(F)==(9,17,18,21,25)
    return F,gamma,W
@lru_cache(None)
def monomials(n,k=0):
    if k==5:return [()] if n==0 else []
    return [(i,)+t for i in reversed(range(n//weights[k]+1))for t in monomials(n-i*weights[k],k+1)]
def weight(m):return sum(x*y for x,y in zip(m,weights))
def matrix(F,n):
    ix={m:i for i,m in enumerate(monomials(n))}
    def row(p,m):
        V=[0]*len(ix)
        for t,z in p.to_dict().items():
            V[ix[tuple(i+j for i,j in zip(m,t))]]=int(z)
        return V
    rows=[row(p,m) for d,p in F.items()for m in monomials(n-d)]
    return nmod_mat(rows,13)if rows else nmod_mat(0,len(ix),13)
def contains(F,p):
    n=weight(p.monoms()[0])
    A=matrix(F,n)
    B=nmod_mat(A.tolist()+[[int(p.to_dict().get(m,0))for m in monomials(n)]],13)
    return A.rank()==B.rank()

def divides(m,t):
    return all(i<=j for i,j in zip(m,t))
def basis(F,N):
    leads=[]
    for n in range(9,N+1):
        M=monomials(n)
        A,r=matrix(F,n).rref()
        for row in A.tolist()[:r]:
            i=next(i for i,t in enumerate(row) if t)
            k=M[i]
            if not any(divides(l,k) for l in leads):leads.append(k)
    return leads
def fiber(leads):
    U=leads+[(0,0,0,0,19)]
    mx=[min(k[i]for k in U if k[i] and sum(k)==k[i])for i in range(5)]
    V=[m for m in product(*map(range,mx)) if not any(divides(l,m)for l in U)]
    return V

def check():
    F,g,W=inputs()
    print('gamma',g)
    for p in (c**18,f**10,h**9,v**7,c**13*u):
        assert contains(F,p)
    for p in [g**13]+[W[i]**13*u**(19-i)for i in range(1,8)]:
        for m in p.monoms():
            assert any(divides(k,m)for k in [(18,0,0,0,0),(0,10,0,0,0),(0,0,9,0,0),(0,0,0,7,0),(13,0,0,0,1)])
    print('row spaces imply u^19 = 0 after linkage')
    leads=basis(F,64)
    assert len(leads)==87
    print(len(leads),max(map(weight,leads)))
    V=fiber(leads)
    print('size',len(V),max(map(weight,V)),[sum(m[-1]==i for m in V)for i in range(19)])
    assert len(V)==391 and max(map(weight,V))==254
    assert len([m for m in V if m[-1]==18])==14
    print('maximum columns',max(len(monomials(n)) for n in range(65)))
    return V
if __name__=='__main__':check()
