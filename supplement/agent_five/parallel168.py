"""MF-01, (12,14) and parallel columns in the first two rows.
Run in MF-01 with tmp/deps on PYTHONPATH.
"""
from pathlib import Path
import subprocess,sys
from math import comb
from functools import lru_cache
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from columns168 import columns,weights,deg,prod,root,conv,write13
from lastgate import forms
from flint import nmod_mpoly_ctx,nmod_mat,nmod_poly,ctx
ctx.threads=1
if not __debug__:raise RuntimeError("Keep assertions")


@lru_cache(None)
def raw():
    R,W,H,G,j,high,M,aa=columns(True)
    a,b,c,d,f,h,v,u,g=R.gens()
    B=root(H,8)
    beta=B[1]/2
    r=(B[2]-beta*beta)/2
    s=(B[3]-2*beta*r)/2
    L=[G[20],beta*G[20]]
    for k in (2,3):L.append(G[k+20]-conv(B,L,k))
    E=[G[i+20]-conv(B,L,i)for i in range(4,10)]
    high.append(E[1]-B[1]*E[0])
    e=[E[i]-E[0]*B[i]for i in range(6)]
    e=[e[2],e[3],e[5]-beta*e[4]]
    p=L[0];x=L[2]-r*p;y=L[3]-s*p+beta*x
    A=j[0]*y-j[1]*x
    B0=j[0]*e[1]-j[1]*e[0]
    C=e[0]*y-e[1]*x
    assert [deg(y) for y in high+[A,B0,C]]==[9,17,18,19,21,25,33,37,49]
    P=W+[0*a]*5+[-u*w for w in W]+[0*a]*12
    P[19]-=g
    F,_,j0,e0,Q0=forms(P)
    assert high[:5]==list(F.values())[:5] and j==j0
    error=high[4]
    assert all(not t%error for t in [high[-1]-F[25],Q0[0]-2*p*x,Q0[1]-2*p*y,
                                      e0[0]-e[0],e0[1]-e[1]])
    return R,high,j,e,[x,y],A,B0,C


def special(a0,b0,d0):
    R,F,j,e,q,A,B,C=raw()
    T=nmod_mpoly_ctx.get(tuple("cfhvu"),13)
    c,f,h,v,u=T.gens()
    repl=(a0+c*0,b0+c*0,c,d0+c*0,f,h,v,u,c*0)
    return T,[p.compose(*repl) for p in F[:3]+F[4:]+[A,B]],-F[3].compose(*repl)


# The next five weights refer to c,f,h,v,u with a,b,d fixed.
wt=(3,5,6,7,13)
def weight(m):
    return sum(i*j for i,j in zip(wt,m))


@lru_cache(None)
def monomials(n,k=0):
    if k==5:return [()] if n==0 else []
    return [(i,)+m for i in reversed(range(n//wt[k]+1)) for m in monomials(n-i*wt[k],k+1)]

def rref_reduction(M):
    A,r=M.rref()
    piv={next(i for i,t in enumerate(row) if t):row for row in A.tolist()[:r]}
    free=[i for i in range(M.ncols()) if i not in piv]
    assert len(free)==M.ncols()-r
    return free,nmod_mat([[(-int(piv[i][j]))%13 if i in piv else int(i==j)
                            for j in free] for i in range(M.ncols())],13)


def close(S,D=45):
    M=[m for i in reversed(range(D+1)) for m in monomials(i)]
    index={m:i for i,m in enumerate(M)}
    rows=[]
    for g in S:
        d=max(map(weight,g.monoms()))
        for i in range(D-d+1):
            for t in monomials(i):
                row=[0]*len(M)
                for m,c in g.to_dict().items():
                    row[index[tuple(int(u)+int(v) for u,v in zip(m,t))]]=int(c)
                rows.append(row)
    free,P=rref_reduction(nmod_mat(rows,13))
    print("Initial rows, columns, free",len(rows),len(M),len(free))
    assert len(M)==912 and len(free)==145
    P=P.tolist()
    for k in range(2):
        for j in range(5):
            t=tuple(int(i==j) for i in range(5))
            def ix(i):return index[tuple(x+y for x,y in zip(M[i],t))]
            lo=next(i for i,m in enumerate(M) if weight(m)+weight(t)<=D)
            U=[P[ix(i)] if i>=lo else [0]*len(free) for i in free]
            # A product is formed only when all terms are still in the box.
            assert all(not any(row[:sum(i<lo for i in free)]) for row in P[lo:])
            Q=nmod_mat([P[ix(i)] for i in range(lo,len(M))],13)-nmod_mat(P[lo:],13)*nmod_mat(U,13)
            remain,B=rref_reduction(Q)
            P=(nmod_mat(P,13)*B).tolist()
            free=[free[i]for i in remain]
        print("Free after multiplying by variables",k+1,len(free))
        assert len(free)==(81,15)[k]
    return free,P,M


def special_length():
    T,W,g=special(1,1,1)
    free,P,M=close(W)
    assert free[-1]==len(M)-1 and not any(M[free[-1]])
    assert max(weight(M[i])for i in free)==13
    U=[]
    for j in range(5):
        U.append(nmod_mat([P[M.index(tuple(v+int(k==j)for k,v in enumerate(M[i])))]
                           for i in free],13))
    eye=U[0]**0
    zero=eye*0
    def ev(p):
        S=zero
        for t,y in p.to_dict().items():
            V=eye*int(y)
            for k,x in zip(t,U):
                if k:V=V*x**int(k)
            S=S+V
        return S
    assert all(x*y==y*x for x in U for y in U)
    assert all(ev(p)==zero for p in W)
    c,f,h,v,u=U
    gamma=ev(g)
    Y=[eye,eye,eye,c,eye,f,h]
    coeff=[sum((x*Y[i-j]for j,x in enumerate(Y[:i+1])),zero)for i in range(7)]+[v]
    endpoint=gamma**13-sum((p**13*u**(19-i)for i,p in enumerate(coeff)),zero)
    print("Rank endpoint, gamma",endpoint.rank(),gamma.rank())
    assert endpoint.rank()==3 and not gamma.rank()
    print("Bound on length",len(free)-endpoint.rank())

def square():
    T=nmod_mpoly_ctx.get(tuple("abcdz"),13)
    a,b,c,d,z=T.gens()
    U=[comb(7,i)*(-z)**i for i in range(8)]
    V=[z**0,a,b,c]
    D=[z**0]
    for i in range(1,4):
        D.append(V[i]-conv(U,D,i))
    H=prod(U,D,9)
    B=root(H,8)
    g=conv(B,B,9)-H[9]
    assert H[4]==7*a*z**3+11*b*z*z+6*c*z+11*z**4
    cz=(d-H[4].subs({"c":0}))/6
    assert g.degrees()[2]<=3
    Y=sum(T.from_dict({m[:2]+(0,)+m[3:]:r for m,r in g.to_dict().items() if m[2]==i})
          *cz**i*z**(3-i) for i in range(4))
    assert Y.degrees()[4]==12 and Y.subs({"z":0})==d**3
    assert T.from_dict({m:x for m,x in Y.to_dict().items() if m[4]==12})==3*z**12
    F=nmod_poly([0,1],13)
    q=sum(int(r)*F**int(m[4])for m,r in Y.to_dict().items())
    assert q.gcd(q.derivative())==nmod_poly([1],13)
    print("Forced squares, polynomial at 1,1,1",q.factor())


if __name__=="__main__":
    special_length()
    square()
