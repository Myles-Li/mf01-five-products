"""A finite section of all the high equations at (a,b,d)=(1,1,1)."""
from fiber391 import *
from flint import nmod_poly
def full(A=1,B=1,D=1):
    I=c**0;O=I-1
    U=[I,A*I,B*I,c,D*I,f,h]
    W=[sum(U[i]*U[n-i]for i in range(n+1))for n in range(7)]+[v]
    P=W+[O]*5+[-u*x for x in W]+[O]*12
    F,L,j,e,Q=forms(P)
    g=-F.pop(19)
    return F,g,W,L,j,e,Q


from collections import Counter
from time import perf_counter
def lead_indices(A):
    a,r=A.rref()
    return [next(i for i,s in enumerate(row)if int(s))for row in a.tolist()[:r]]
def relations(F):
    F0,_,_=inputs()
    leads=basis(F0,64)
    out={}
    for n in sorted(set(map(weight,leads))):
        A=matrix(F0,n)
        rows,cols=lead_indices(A.transpose()),lead_indices(A)
        B=nmod_mat([[int(A[i,j]) for j in cols] for i in rows],13).inv()
        pairs=[(p,m) for d,p in F.items()for m in monomials(n-d)]
        P=[pairs[i][0]*R.from_dict({pairs[i][1]:1}) for i in rows]
        M=monomials(n)
        for m in leads:
            if weight(m)!=n:continue
            k=cols.index(M.index(m))
            raw=sum((int(B[k,j])*p for j,p in enumerate(P)),0*c)
            assert max((weight(t),t)for t in raw.monoms())==(n,m)
            assert int(raw[m])==1
            out[m]=R.from_dict({t:-int(z)for t,z in raw.to_dict().items()if t!=m})
    return out
def plus(t,i):
    return t[:i]+(t[i]+1,)+t[i+1:]
def minus(t,i):
    return t[:i]+(t[i]-1,)+t[i+1:]
def ordered(V):
    return sorted(V,key=lambda m:(weight(m),m))

def normal(rules,V):
    index=set(V)
    @lru_cache(None)
    def nf(m):
        if m in index:return R.from_dict({m:1})
        if m in rules:
            pairs=rules[m].to_dict().items()
        else:
            i=next(i for i,q in enumerate(m) if q and minus(m,i) not in index)
            previous=nf(minus(m,i))
            pairs=((plus(t,i),z)for t,z in previous.to_dict().items())
        return sum((int(z)*nf(t) for t,z in pairs),0*c)
    def poly(p):return sum((int(z)*nf(t)for t,z in p.to_dict().items()),0*c)
    return nf,poly

def build(A=1,B=1,D=1):
    t0=perf_counter()
    F,g,W,L,j,e,Q=full(A,B,D)
    rs=relations(F)
    V=ordered(fiber(list(rs)))
    k=(0,0,0,0,19)
    nf,red=normal(rs,V+[k])
    print('start',len(V),perf_counter()-t0,flush=True)
    link=u**19-g**13+sum(W[i]**13*u**(19-i)for i in range(1,8))
    X=red(link)
    print('link',len(X),nf.cache_info(),perf_counter()-t0,flush=True)
    assert int(X[k])==1 and all(m==k or weight(m)<247 for m in X.monoms())
    rs[k]=u**19-X
    nf.cache_clear()
    nf,red=normal(rs,V)
    def row(p):
        q=p.to_dict()
        assert q.keys()<=set(V)
        return [int(q.get(m,0))for m in V]
    M=[nmod_mat([row(nf(plus(m,i)))for m in V],13) for i in range(5)]
    print('matrices',nf.cache_info(),perf_counter()-t0,flush=True)
    return M,V,red,(F,g,W,L,j,e,Q,link)

from itertools import combinations
def directsum(rows):
    Y=nmod_mat([row for M in rows for row in M.tolist()],13)
    E,r=Y.rref()
    if not r:return nmod_mat(0,E.ncols(),13)
    return nmod_mat(E.tolist()[:r],13)
def quotient(M,V,red,raw):
    F,g,W,L,j,e,Q,link=raw
    def row(p):
        q=red(p).to_dict()
        return [int(q.get(m,0))for m in V]
    rel=nmod_mat([row(f) for f in list(F.values())+[link]],13)
    for X,Y in combinations(M,2):
        rel=directsum([rel,X*Y-Y*X])
    print('after commuting',len(V)-rel.nrows(),flush=True)
    sizes=[len(V)-rel.nrows()]
    while True:
        q=directsum([rel]+[rel*X for X in M])
        if q.nrows()==rel.nrows():break
        rel=q
        sizes.append(len(V)-rel.nrows())
        print('after multiplication',len(V)-rel.nrows(),flush=True)
    print('basis after closure',len(V)-rel.nrows(),flush=True)
    return rel,sizes

def square():
    # Specialize at a=b=d=1. D_3 is determined by H_4=1.
    from math import comb
    z=nmod_poly([0,1],13)
    one=z**0
    # Multiply D and H by z so the Laurent pole cancels.
    U=[comb(7,i)*(-z)**i for i in range(8)]
    X=[z,(one-U[1])*z]
    X.append(z-X[1]*U[1]-X[0]*U[2])
    X.append((X[0]*U[4]+X[1]*U[3]+X[2]*U[2]-z)//(7*z))
    H=[sum((U[i-j]*X[j]for j in range(4)if 0<=i-j<8),0*z) for i in range(10)]
    assert H[1]==H[2]==H[4]==z
    # H/z = (1-z*y)^7 D.  W^10 = ((1-z*y)D^2)^10 and
    # sqrt(H/z)= (H/z)^7 mod y^10. Use Laurent arithmetic via a shift.
    V=[one]
    for i in range(7):
        V=[sum((V[j]*H[n-j]for j in range(min(n+1,len(V)))),0*z)for n in range(10)]
    assert not V[9]%(z**4)
    A=-2*(V[9]//(z**4))
    print('z^3 F9',A)
    assert A.degree()==12 and A[0] and A.gcd(A.derivative())==one

if __name__=='__main__':
    square()
    M,V,red,raw=build()
    rel,seq=quotient(M,V,red,raw)
    assert seq==[135,53,12]
    print('PASS: special fiber length = generic rank = 12')

