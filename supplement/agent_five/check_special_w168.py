"""Short, integer-only terminal test for the b=4 and b=10 witnesses.
See SPECIAL_W168.md. A matrix not commuting with another is allowed:
we rule out a nonzero column that is a common eigenvector.
"""
from pathlib import Path
if not __debug__:raise RuntimeError("enable assertions")
here=Path(__file__).resolve().parent
def det(A):
    A=[r[:] for r in A]
    d=1
    for j in range(len(A)):
        k=next((i for i in range(j,len(A))if A[i][j]),None)
        if k is None:return 0
        if k!=j:
            A[j],A[k]=A[k],A[j];d=-d
        d=d*A[j][j]%13
        t=pow(A[j][j],-1,13)
        for i in range(j+1,len(A)):
            m=A[i][j]*t%13
            A[i]=[(u-m*v)%13 for u,v in zip(A[i],A[j])]
    return d
def comm(A,B):
    n=len(A)
    return [[sum(A[i][j]*B[j][k]-B[i][j]*A[j][k]for j in range(n))%13
             for k in range(n)]for i in range(n)]
def read(name):
    with (here/name).open()as f:
        d,t,n=map(int,next(f).split())
        assert d==85 and t==0 and n in (1,7)
        mats=[[list(map(int,next(f).split()))for j in range(n)]for i in range(6)]
        assert all(len(r)==n and all(0<=x<13 for x in r)for M in mats for r in M)
        assert not f.read().strip()
        return mats

def check4(A):
    assert len(A)==6 and len(A[0])==7
    assert all(x[0]==[int(j==i+1)for j in range(7)]for i,x in enumerate(A))
    C,D,F=A[:3]
    J=comm(C,D)[1:]+[comm(C,F)[1]]
    print("b=4 commutator minor determinant",det(J),flush=True)
    assert det(J)==11

def check10(A):
    assert len(A)==6 and len(A[0])==1
    c,d,f,h,v,u=[M[0][0]for M in A]
    assert (c,d,f,h,v,u)==(6,6,7,8,10,1)
    def conv(F,G,i):
        return sum(F[j]*G[i-j]for j in range(i+1)if j<len(F)and i-j<len(G))%13
    H=[1,1,10,c,d,f,h]
    W=[conv(H,H,i)for i in range(7)]+[v]
    P0=W+[0]*5+[-u*x for x in W]+[0]*12
    S=[1]
    for i in range(1,17):S.append(7*(P0[i]-conv(S,S,i))%13)
    g=(P0[19]-conv(S,S,19))%13
    ell=(conv(S,S,20)-P0[20])%13
    residual=(g**13-sum(w**13*u**(19-i)for i,w in enumerate(W)))%13
    print("b=10",W,"g",g,"ell",ell,"residual",residual,flush=True)
    assert W==[1,2,8,6,7,3,4,10]and (g,ell,residual)==(3,8,1)
if __name__=="__main__":
    check4(read("special_w4.txt"))
    check10(read("special_w10.txt"))

