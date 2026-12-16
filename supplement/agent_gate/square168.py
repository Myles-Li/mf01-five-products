"""Exact F13[x] coefficient and residue tests for g small, M reducing to a square."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx as T,nmod_poly as Poly,ctx
from math import comb
ctx.threads=1
R=T.get(('a','b'),13)
a,b=R.gens()
I=a**0;O=0*I
def mult(a,b):
 return [sum(a[i]*b[k-i] for i in range(max(0,k-len(b)+1),min(k+1,len(a))))for k in range(len(a)+len(b)-1)]
def minors(v,u):return [v[1]*u[2]-v[2]*u[1],v[2]*u[0]-v[0]*u[2],v[0]*u[1]-v[1]*u[0]]
def dot(v,w):return sum(i*j for i,j in zip(v,w))
def hermite():
    # Reversed y^n(y-1)^m projections with H(1)=1 or 0 after reflection
    from flint import fmpq_poly as Q
    t=Q([0,1])
    H=(t**11*(t-1)**13).integral()
    def red(f):
        return Poly([int(c.p)*pow(int(c.q),-1,13)%13 for c in f.coeffs()],13)
    y=Poly([0,1],13)
    assert red(H)==-y**25+y**13+y**12
    A=y**6*(y**7-(y-1)**7)
    assert (red(H)-A)%(y**6*(y-1)**7)==0 and red(H)(1)==1
    print("Hermite normalization and half interpolation checked")
def Sgate(S):
    B=[I]
    for i in range(1,9): B.append((S[i]-sum(B[j]*B[i-j]for j in range(1,i)))/2)
    G=mult(B,B)
    J0=[g-s for g,s in zip(G,S)]
    J=[J0[10],J0[11],J0[13]-B[1]*J0[12]/2]
    def gate(h,cond=False):
        v=h[:];L=[]
        for i in range(4):
            L.append(v[i])
            for j in range(9):v[i+j]-=B[j]*L[i]
        def pi(v):return [v[2]-v[0]*B[2],v[3]-v[0]*B[3],v[5]-v[0]*B[5]-(v[4]-v[0]*B[4])*B[1]/2]
        if cond:return L[1]-L[0]*B[1]/2,v[5]-v[4]*B[1]
        return L,pi(v[4:]),pi(mult(L,L))
    return J0[9],J,B,gate
def no_endpoint():
    D=[I,3*I,a,b]
    S=mult([(-1)**j*comb(7,j)for j in range(8)],D)+[O]*6
    f9,J,B,gate=Sgate(S)
    h=[-((-1)**j)*comb(7,j)*I for j in range(1,8)]+[O]*6
    q,y=gate(h,True)
    assert not q and y==6*a*a+2*a*b+8*a-b+10
    L,E,Q=gate(h)
    det=dot(J,minors(E,Q))
    A=f9.resultant(y,1)
    K=y.resultant(det,1)%A
    assert A==5*a**5+3*a**3+7*a*a+11*a+12
    assert K==4*a**4+5*a**3+12*a*a+a+12 and K.gcd(A)==I
    print("non-endpoint square case",A,K,"gcd",K.gcd(A))

def tails():
    for p in [13,169]:
        u=Poly([0,1],p)
        h=[1+u*0,u**0]
        for i in range(2,18):
            h.append(((1+u if i==2 else 0)-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        if p==13:
            assert h[8]==9*u*(u+1)*(u*u+u+8)
            assert h[9]==2*u*(u+3)*(u+1)**2
            assert h[10]==8*u*(u+9)*(u+1)**3
            assert h[11]==6*u*(u+1)**4
            assert h[12]==7*u*(u+1)**5
        else:
            assert [int(h[j](-1))for j in range(8,14)]==[130,65,143,91,52,12]
    print("endpoint radical coefficients checked")
def one_endpoint(m):
    n=13-m
    D=[I,a,b]
    Z=[I*(-1)**j*comb(n,j)for j in range(n+1)]
    S=mult(Z,D)+[O]*(m+1)
    f9,J,B,gate=Sgate(S)
    A=[comb(n-1+i,i)*I for i in range(m)]
    H=[O]*(m-1)+[I]
    C=([O]*(2*m-11)+mult(Z,mult(D,D))[::-1])[:m]
    cols=[mult(Z,x[::-1])for x in [A,H,C]]
    X,Y=zip(*(gate(x,True)for x in cols))
    v=minors(X,Y)
    L,E,Q=gate([dot(v,w)for w in zip(*cols)])
    det=dot(J,minors(E,Q))
    def minor(v,u):return v[0]*u[1]-u[0]*v[1]
    res=minor(J,Q)**2-4*minor(J,E)*minor(E,Q)
    Z=(a*a-4*b if m==7 else I)
    f=f9//Z
    assert f*Z==f9
    def t(i):return f.resultant(det,i).gcd(f.resultant(res,i))
    assert f.resultant(v[0],0).gcd(f.resultant(v[1],0)).gcd(f.resultant(v[2],0))==I
    if m==6:
        assert t(0)==b**25
    if m==7:
        assert t(0)==b**28*(b-1)**13
        assert t(1)==(a-1)**4*(a+2)**13*a**28
        assert f(1,1) and f(0,1)
    print("multiplicity one",m,"residual gcd",t(0).factor(),t(1).factor())
if __name__=="__main__":
    hermite()
    tails()
    no_endpoint()
    one_endpoint(6)
    one_endpoint(7)
