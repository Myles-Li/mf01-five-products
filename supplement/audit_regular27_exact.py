"""Alternative terminal check. Read the witness coefficients only.
Prove each advertised exceptional factorization and reconstruct P directly.
No powers of truncated Frobenius series or per-chart reduction code.
"""
from flint import nmod_poly, ctx
from math import comb, prod
from pathlib import Path
import os
if not __debug__:raise RuntimeError("assertions required")
ctx.threads=1
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)

Y=nmod_poly([0,1],13)
one=Y**0
zero=Y*0

def check(k,path,offset,exception,expected):
    raw=(Path(path)/'final.coeff').read_bytes()
    n=len(raw)//12
    assert n and n*12==len(raw) and max(raw)<13
    rows=[nmod_poly(list(raw[i*n:(i+1)*n]),13) for i in range(12)]
    d0=rows[0]
    T=Y+offset
    exc=prod(((T-i)**s for i,s in exception.items()),start=one)
    m,rem=divmod(d0,exc)
    assert not rem and m.degree()>0
    h=one
    for v in rows[2:7]:h=h*v%d0
    assert h.gcd(m)==one and not pow(h,max(exception.values()),exc)
    # Hence every denominator-zero root of d0 and all its multiplicity
    # are in exc, and every root of exc is denominator-zero.
    def coordinates():
        for i in range(2,7):
            r=rows[i]
            a,inv,_=r.xgcd(m)
            assert a==one
            v=rows[i+5]*inv%m
            assert not (v*r-rows[i+5])%m
            yield v
    z,c,d,e,g=coordinates()
    a=(1+(1 if k==3 else 2)*z)%m
    b=(T+(0 if k==3 else 3)*z*z)%m
    Q=[one,a,b,c,d,e]
    value=zero
    for q in Q:value=(value*z+q)%m
    nonzero=z*e%m*g%m*value%m
    drop=m.gcd(pow(nonzero,m.degree(),m))
    regular,rem=divmod(m,drop)
    assert not rem and regular.gcd(nonzero)==one
    def product(X,W,size):
        return [sum((X[i]*W[j-i] for i in range(max(0,j+1-len(W)),min(len(X),j+1))),zero)%m for j in range(size)]
    def root(V,n):
        X=[one]
        for i in range(1,n+1):
            X.append((V[i]-sum((X[j]*X[i-j] for j in range(1,i)),zero))*7%m)
        return X
    # all vectors in descending order
    P=product([comb(14+k,i)*pow(-z,i,m)%m for i in range(15+k)],Q,33)
    P[6]=(P[6]+g)%m
    P[19]=(P[19]-2*g*pow(z,13,m))%m
    S=root(P,16)
    B=root(S,8)
    J=[(x-y)%m for x,y in zip(product(B,B,17),S)]
    G=[(x-y)%m for x,y in zip(product(S,S,33),P)]
    assert not any(J[:9]+G[:17])
    L=[]
    E=G[:]
    for i in range(20,24):
        v=E[i]
        L.append(v)
        for j in range(9):E[i+j]=(E[i+j]-v*B[j])%m
    assert not any(E[20:24])
    h=7*B[1]%m
    high=regular
    for F in (J[9],G[17],G[18],G[19],L[1]-h*L[0],E[25]-B[1]*E[24]):
        high=high.gcd(F)
    def pi(X):
        R=[(x-X[0]*y)%m for x,y in zip(X,B)]
        return R[2],R[3],(R[5]-h*R[4])%m
    A,D,U=pi(J[8:]),pi(E[24:]),pi(product(L,L,9))
    det=sum((A[i]*(D[(i+1)%3]*U[(i+2)%3]-D[(i+2)%3]*U[(i+1)%3]) for i in range(3)),zero)
    stages=tuple(q.degree() for q in (d0,exc,m,regular,high,high.gcd(det)))
    print(k,stages,flush=True)
    assert stages==expected and stages[-1]==0
if __name__=='__main__':
    check(1,'agent_gate',1,{0:19,2:18,4:17,6:6,8:4,10:33,11:3,12:15},(16533,115,16418,16405,16342,0))
    check(2,'agent_cross/q4',1,{0:17,2:17,7:2,8:3,9:13,10:33,12:22},(19159,107,19052,19043,18995,0))
    check(3,'agent_cross/q4_170',6,{0:17,1:25,2:17,8:6,10:33},(18390,98,18292,18291,18243,0))
