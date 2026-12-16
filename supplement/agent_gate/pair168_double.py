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

R=T.get(('a','b','c','e'),13)
a,b,c,e=R.gens()
I,O=a**0,a*0
def LC(m=1):
    M=[I,O,b,c]+[e*a**i for i in range(10)]
    M[13]-=a**13
    h=[I];d=[I]
    for i in range(1,14):
        h.append((M[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        d.append((h[i]-sum(d[k]*d[i-k]for k in range(1,i)))/2)
    return h,d
h,d=LC()
def ev(F):return F.compose(a,b,c,O)

from flint import nmod_mat as Mat
def rank_test():
    r1=[I,0*I,-3*I,2*I]
    HH=lambda p:p.compose(a,-3*I,2*I,O)
    Hc=[HH(h[i].derivative(2)) for i in range(9,13)]
    He=[HH(h[i].derivative(3)) for i in range(9,13)]
    print("local h9..12 derivatives",Hc,He)
    for f in [Hc,He]:
        assert all(not (f[i+2]-(a+1)*f[i+1]+a*f[i]) for i in [0,1])
    det=Hc[0]*He[1]-Hc[1]*He[0]
    print("det",det.factor())
    assert not det%(a+2)**6 and det and det.degrees()[0]==6
    assert HH(h[13])==6*(a+2)**13 and HH(d[5])==6 and HH(d[6])==8
def response_13():
    m=169
    A=Poly([0,1],m)
    def mul(F,G):return [sum(F[j]*G[i-j]for j in range(max(0,i-len(G)+1),min(i+1,len(F))))for i in range(len(F)+len(G)-1)]
    W=mul([comb(13,j)*(-A)**j for j in range(14)],[A**0,13*A,-3+91*A**2,2-39*A+455*A**3])
    h=[A**0]
    for i in range(1,14):h.append((W[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
    def lift(P):
        assert all(int(c)%13==0 for c in P.coeffs())
        return Poly([int(c)//13 for c in P.coeffs()],13)
    Z=lift(h[11]-(A+1)*h[10]+A*h[9])
    V=lift(h[12]-(A+1)*h[11]+A*h[10])
    xx=Poly([0,1],13)
    assert Z==-(xx+2)**9*(xx*xx+xx+2)
    assert V==10*(xx-1)*(xx+2)**9*(xx*xx+7)
    print("13-responses",Z.factor(),V.factor())
def edge():
    R1=a;u=b
    Z=-(u+2)**9*(u*u+u+2)
    V=10*(u-1)*(u+2)**9*(u*u+7)
    assert (u*u+u+2).gcd(V)==I
    f=Z+2*(u+1)
    T0=R1**3*(u+2)**13-3
    dd=-3*(R1**2-1)/4
    Tq=-R1**2*(V-2*u)-2-dd
    P=24*T0+5*Tq**2
    print("obstructions",f.factor(),T0.resultant(R1**5-1,0).gcd(f).factor(),P.resultant(R1**5-1,0).gcd(f).factor())
    assert T0.resultant(R1**5-1,0).gcd(f//(u-1)**4)==I
    assert P.resultant(R1**5-1,0).gcd(f//(u-1)**4)==I
    assert P.compose(a,I,c,e).gcd(a**5-1)==a-1
def matrix():
    z=[1,-3,2,0]
    L=Mat([[int(p.derivative(i)(*z))for i in [1,2,3]]+[p.derivative(3).derivative(0)(*z),p.derivative(3).derivative(0).derivative(0)(*z)]for p in [h[9],h[10],d[5],h[11],d[6],h[12],d[7],h[13]]],13)
    K=Mat([row[:3]for row in L.tolist()[:3]],13)
    Z=Mat([row[3:]for row in L.tolist()[:3]],13)
    RHS=-K.inv()*Z
    P=Mat(L.tolist()[3:],13)*Mat(RHS.tolist()+[[1,0],[0,1]],13)
    print("collision",K.det(),RHS,P)
    assert P==Mat([[7,2],[8,1],[8,7],[4,6],[3,3]],13)
    assert P*Mat([[9],[1]],13)==Mat([[0],[8],[1],[3],[4]],13)
def neg_side():
    y=Poly([0,1],2197)
    def mult(f,g):return [sum(f[j]*g[i-j]for j in range(max(0,i-len(g)+1),min(i+1,len(f))))for i in range(len(f)+len(g)-1)]
    W=mult([(-1)**i*comb(14,i)*y**0 for i in range(15)],[y**0,14*y**0,y+102])
    K=[y**0]
    for i in range(1,14):K.append((W[i]-sum(K[k]*K[i-k]for k in range(1,i)))/2)
    v=K[11]-K[9]-4*y*K[9]
    assert int(v[0])==1183 and int(v[1])%169==0
    assert int(v[2])%169==65 and int(v[3])%13==int(v[4])%13==0
    assert (1183//169-2*5)%13==10
    print("neg response",v%(y**6))
rank_test()
response_13()
edge()
matrix()
neg_side()
