"""Independent check for the scalar 17-row b=4 and 10 cases.
Uses only stdlib. --inputs additionally checks specialization of the raw
symbolic 17 rows and base gamma^4*v^4 in the local working files.
"""
from pathlib import Path
import os,ctypes,sys
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError("keep assertions")
root=Path(__file__).resolve().parent.parent
src=root/'tmp'/'nonpar'
def matrices(b):
    it=iter(map(int,(root/'scalar168'/f'sm{b}.out').read_text().split()))
    n={4:6,10:2}[b]
    assert (next(it),next(it),next(it))==(162,b,n)
    S=[[[next(it)for _ in range(n)]for _ in range(n)]for _ in range(6)]
    assert all(0<=a<13 for M in S for r in M for a in r)
    assert next(it,None)is None
    return S
def left(x,M):return [sum(a*v for a,v in zip(x,c))%13 for c in zip(*M)]
def right(M,x):return [sum(a*v for a,v in zip(r,x))%13 for r in M]
def check4():
    C,D,F,H,V,U=matrices(4)
    assert all(M[0]==[int(k==i+1)for k in range(6)]for i,M in enumerate((C,D,F,H,V)))
    r=[0,3,2,1,3,-1]
    a=left(left(r,C),D);b=left(left(r,D),C)
    assert [(x-y)%13 for x,y in zip(a,b)]==[1,0,0,0,0,0]
    print('b=4, rCD, rDC, difference is e_1:',a,b)
def check10():
    S=matrices(10)
    U=S[-1]
    assert U==[[0,11],[0,1]]and [left(r,U)for r in U]==U
    # u != 0 forces u=1 and V/G=(1,6).
    V=[1,6]
    assert right(U,V)==V
    vals=[right(M,V)for M in S]
    assert all(y==6*x%13 for x,y in vals)
    c,d,f,h,v,u=[x for x,y in vals]
    assert (c,d,f,h,v,u)==(6,6,7,8,10,1)
    def mul(P,Q,n):
        R=[0]*(n+1)
        for i,x in enumerate(P):
            for j,y in enumerate(Q):
                if i+j<=n:R[i+j]=(R[i+j]+x*y)%13
        return R
    H=[1,1,10,c,d,f,h]
    W=mul(H,H,6)+[v]
    P=mul(W,[1]+[0]*12+[-u],19)
    # Frobenius gives sqrt(P) = P^7 (1 - P[1]/2 y^13) modulo y^17.
    A=[1]+[0]*12+[(-7*P[1])%13]
    for _ in range(7):A=mul(A,P,16)
    AA=mul(A,A,19)
    assert AA[:17]==P[:17]
    g=(P[19]-AA[19])%13
    residual=(g**13-sum(x**13*u**(19-i)for i,x in enumerate(W)))%13
    assert g==3 and residual==1
    print('b=10, W,g,endpoint residual',W,g,residual)
def encode(m):
    q=0
    for i in m:
        assert 0<=i<128
        q=128*q+i
    return q
def stream(file,symbolic):
    with file.open()as f:
        p,n=map(int,next(f).split());assert p==13
        for _ in range(n):
            D,k=map(int,next(f).split())
            result=[{},{}]if symbolic else [{}]
            for i in range(k):
                row=list(map(int,next(f).split()))
                assert len(row)==(8 if symbolic else 7)
                x=row[-1];assert 0<x<13
                m=encode(row[:6])
                if symbolic:
                    for j,b in enumerate((4,10)):
                        H=result[j]
                        H[m]=(H.get(m,0)+x*pow(b,row[6],13))%13
                else:
                    assert m not in result[0]
                    result[0][m]=x
            yield D,[{k:z for k,z in R.items()if z}for R in result]
        assert not f.read().strip()
def square(A):
    Z={}
    # Each exponent stays below 128 throughout (maximum weight 104).
    for i,x in A.items():
        for j,y in A.items():Z[i+j]=(Z.get(i+j,0)+x*y)%13
    return {k:z for k,z in Z.items()if z}
def inputs():
    L=[stream(src/f'sm{b}.in',False)for b in (4,10)]
    count=[0,0];n=0
    for D,H in stream(src/'symbol.dat',True):
        n+=1
        for j,R in enumerate(L):
            d,Q=next(R)
            assert (D,H[j])==(d,Q[0])
            count[j]+=len(H[j])
    assert n==17 and all(next(R,None)is None for R in L)
    print("17 rows matching after specialization, terms",count)
    [(D,g)]=stream(src/'base.dat',True);assert D==19
    for i,b in enumerate((4,10)):
        [(d,Q)]=stream(src/f'sm{b}goal.in',False)
        assert d==104
        assert {k+4*128:r for k,r in square(square(g[i])).items()}==Q[0]
        assert (src/f'sm{b}.out').read_bytes()==(root/'scalar168'/f'sm{b}.out').read_bytes()
        print("G=v^4 gamma^4 and output bytes match",b,len(Q[0]))
if __name__=='__main__':
    check4()
    check10()
    if '--inputs' in sys.argv:inputs()

