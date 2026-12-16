"""Recover exact multiplication identities after dehomogenizing a relative staircase."""
from frob13 import *
from flint import nmod_poly,nmod_mat
from functools import lru_cache
def data(name):
    K={};raw={}
    with open('tmp/'+name+'.rel')as f:
        p,n,start=map(int,next(f).split())
        for row in f:
            k,h=map(int,row.split())
            V=[]
            for _ in range(h):
                q=list(map(int,next(f).split()))
                m=tuple(q[:n])
                if q[n]:
                    assert len(q)==n+1
                    V.append(m)
                else:
                    assert len(q)==n+1+len(V)
                    raw[m]={v:c for v,c in zip(V,q[n+1:])if c}
            K[k]=V
    return p,n,start,K,raw
def staircase(name,w=None):
    p,n,start,K,raw=data(name)
    if not w:w=tuple(range(1,n+1))
    assert w[0]>=1
    for k,V in K.items():
        assert all(sum(a*b for a,b in zip(w,m))==k-start for m in V)
    def order(m):return (sum(a*b for a,b in zip(w[1:],m)),tuple(-x for x in m))
    for m,V in raw.items():
        assert all(order(u[1:])<order(m[1:])for u in V)
    red={m[1:]:{v[1:]:c for v,c in V.items()}for m,V in raw.items()}
    B=sorted([m[1:]for j in range(w[0])for m in K[max(K)-j]],key=order)
    return p,B,red,order
def actions(name,w=None,*,max_weight=None):
    p,B,red,order=staircase(name,w)
    # An optional smaller list is valid only if all variable products
    # reduce to it below. An incomplete reduction raises ValueError.
    if max_weight is not None:
        B=[m for m in B if order(m)[0]<=max_weight]
    n=len(B[0]);N=len(B)
    assert B[0]==(0,)*n
    idx={m:i for i,m in enumerate(B)}
    units=tuple(tuple(int(j==i)for j in range(n))for i in range(n))
    def plus(m,t):return tuple(a+b for a,b in zip(m,t))
    def diff(m,t):return tuple(a-b for a,b in zip(m,t))
    @lru_cache(None)
    def nf(m):
        if m in idx:return nmod_poly([0]*idx[m]+[1],p)
        if m in red:
            r=nmod_poly([],p)
            for u,c in red[m].items():r+=nf(u)*c
            return r
        for t in units:
            u=diff(m,t)
            if min(u)>=0 and u not in idx:
                v=nmod_poly([],p)
                for i,c in enumerate(nf(u).coeffs()):
                    if c:
                        z=plus(B[i],t)
                        assert order(z)<order(m)
                        v+=nf(z)*c
                return v
        raise ValueError(('incomplete',m))
    def row(m):
        x=nf(m)
        return x.coeffs()+[0]*(N-len(x))
    A=[nmod_mat([row(plus(m,u))for m in B],p)for u in units]
    return B,A
if __name__=='__main__':
    for name in ('gamma3','gamma2'):
        p,B,red,order=staircase(name)
        print(name,len(B),len(red),flush=True)
        B,M=actions(name)
        print('commuting',[(M[0]*q-q*M[0]).rank()for q in M[1:]])
        h=M[0].charpoly()
        print('factor',[(f.degree(),k)for f,k in h.factor()[1]])

def primitive(B,M,index=0):
    n=len(B);p=int(M[0].modulus())
    v=nmod_mat([[1]+[0]*(n-1)],p);U=[]
    for _ in range(n+1):
        U.append(v.tolist()[0]);v=v*M[index]
    K=nmod_mat(U[:-1],p)
    C=nmod_mat([U[-1]]+[X.tolist()[0]for X in M],p)*K.inv()
    h,*W=[nmod_poly(r,p)for r in C.tolist()]
    h=nmod_poly([0]*n+[1],p)-h
    r=nmod_poly([1],p)
    for f,k in h.factor()[1]:r*=f
    return h,r,[nmod_poly([1],p)]+[u%r for u in W]
def at(f,r,W):
    p=r.modulus();q=nmod_poly([],p)
    @lru_cache(None)
    def term(m):
        for i,k in enumerate(m):
            if k:
                t=list(m);t[i]-=1
                return (term(tuple(t))*W[i])%r
        return nmod_poly([1],p)
    for m,c in f.to_dict().items():q+=int(c)*term(m)
    return q%r
def projected(r,W):
    R,F,L,J,E,Q=high()
    a,b,c=W[:3]
    v=[a,c-a*b*5]
    def pair(G):
        q=[at(f,r,W)for f in G]
        return [(q[i+1]-v[i]*q[0])%r for i in (0,1)]
    A,B=pair(J);D,H=pair(E);U,V=pair(Q)
    # binary quadratic resultant (4 A,-4 D,U), (4 B,-4 H,V)
    T=(A*V-B*U)**2-4*(A*H-B*D)*(D*V-H*U)
    return T%r

