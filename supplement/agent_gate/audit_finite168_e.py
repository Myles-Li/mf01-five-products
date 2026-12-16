"""Independent finite non-square audit; ordinary powers and truncated jets."""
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


R=T.get(('x','t','b','z'),13)
x,t,b,z=R.gens()
O=x*0;I=x**0

from itertools import combinations
X=x*x;Y=X-1
def coeff(f,i,j=0):return R.from_dict({tuple(e0 if k!=j else 0 for k,e0 in enumerate(m)):a for m,a in f.to_dict().items()if m[j]==i})
def c(f,i):return coeff(f,i)
def tr(f):return f%(z*z)
def jc(f):return coeff(f,1,3)
def lift(A,d):
    rev=sum(x**i*c(A,2*d-i) for i in range(d+1))
    t=I
    for i in range(7):t=tr(t*rev)%x**(d+1)
    s=sum(c(t,i)*x**(d-i)for i in range(d+1))
    test=tr(s*s-A)
    assert test%x**d==test
    return s
def forms(P):
    S=lift(P,16);B=lift(S,8)
    J=tr(B*B-S);G=tr(S*S-P)
    H=G%x**13
    U=tr(H//B)
    e=tr(H-U*B)
    assert e%x**8==e
    return [c(J,7),c(G,15),c(G,13),c(U,3),c(e,7),c(U,1),c(J,5),c(J,3),c(e,5),c(e,3),c(B,5),c(B,3)],(c(J,6),c(e,6),c(B,6),c(G,14),c(U,4),c(U,2))
def rows(B):
    N=(X+t)*(X+B)**2
    P=(x**26-1)*N
    cols=[x*Y**14,x*Y**13,x**13,x*Y**12,x*Y**11,x*Y**10,x**13*N,x*Y**9]
    out=[]
    for T0 in cols:
        L,s0=forms(P+z*T0)
        assert all(f==jc(f)*z for f in L)
        out.append([jc(f)for f in L])
    return [list(u)for u in zip(*out)],s0
def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in M[1:]])for i,v in enumerate(M[0])if v),O)

def rankcheck():
    L,(j,e,c0,*_)=rows(-I)
    assert (j,e,c0)==(3*(t+1)**5,(t+1)**13,10*t+6)
    Orows=L[:5]+[[e*v-j*w for v,w in zip(L[i],L[i+2])]for i in [6,7]]
    S0=L[:6]
    S1=S0+[[w-c0*v/2 for v,w in zip(L[10],L[11])]]
    u=t+1
    for cols,targets in [
      ([0,1,2],[u**9,u**9,u**3]),
      ([0,1,2,3],[u**15,u**15,u**8]),
      ([0,1,2,3,6],[u**15,t*t*u**15,t*u**8]),
      ([0,1,2,3,4],[u**21,u**21,u**13]),
      ([0,1,2,3,4,6],[u**26,None,t*(t+5)*u**13]),
      ([0,1,2,3,4,5],[u**33,None,(t+2)*u**18])]:
        for A,goal in zip((Orows,S0,S1),targets):
            if goal is None: continue
            d=O
            for use in combinations(A,len(cols)):
                m=[[row[k]for k in cols]for row in use]
                d=d.gcd(det(m))
            assert d==goal,(d,goal)
        print('rank gcd verified for columns',cols)
    assert all(not a[6].compose(x,O,b,z)for a in S0)
    assert c(det([r[:3]for r in L[:3]]).compose(x,O,b,z),0)
rankcheck()

def remain():
    L,(j,e,c0,*_)=rows(b)
    M=(X+t)*(X+b)**2
    S=(X+t)**7*(X+b)
    D=sum((comb(13,i)//13)*((-1)**(13-i)-t**(13-i))*X**i for i in range(1,13))
    U=(X**13)%S;V=(D*M)%S
    Z=c(U,14)*V-c(V,14)*U
    A=c(Z,12);B=c(Z,10)-A*c0
    fix=lambda f:f.compose(x,t,-I,z)
    assert fix(c(U,14))==(t+1)**6 and fix(c(V,14))==2*(t+1)**9
    assert fix(A)==10*(t+1)**16 and fix(B)==11*(t-2)*(t+1)**16
    gate=[e*A*(A*u-B*v)-(2*B-c0*A)*(B*w-A*k)for u,v,w,k in zip(L[11],L[10],L[8],L[9])]
    T=L[:6]+[gate]
    for i,cols,j,k,f,p0 in [(8,[0,1,2,3,6],4,5,9,6),(11,[0,1,2,3,4],5,7,2,8)]:
        def asint(P):return int(P(0,i,-1,0))
        A=[[row[l]for l in cols]+[row[j]+f*(b+1)*row[k]]for row in T]
        m=asint(det([r[:5]for r in A[:5]]));assert m
        u,v=[det(A[:5]+[r])for r in A[5:]]
        assert not asint(u) and not asint(v)
        assert asint(u.derivative(1)*v.derivative(2)-v.derivative(1)*u.derivative(2))==p0
        print('E t',i,'pivot',m,'derivative det',p0)
remain()

def end():
    # Use t for r = h^13, b for -1+delta, z as the perturbation variable.
    global tr
    P=(x**26-2*t*x**13)
    targets=[]
    for V in ((X+b)**2,x*Y,x,I):
        L,(_,_,_,g14,l4,l2)=forms(P*(X*(X+b)**2+z*V))
        assert all(not i for i in [*L[3:6],l4,l2])
        targets.append([jc(f).compose(x,t,-I,z)for f in [*L[:2],g14]])
    print('E t=0 rows',targets)
    assert targets==[[0,-t,0],[10,0,0],[8,-1,t],[0,0,-1]]
    tr=lambda f:f
    _,(_,_,_,g14,_,_)=forms(P*(X+z)*(X+b)**2)
    assert not g14
    tr=lambda f:f%z**3
    L,_=forms(P*((X+z)*(X-1)**2+t*z*(6*x*Y+12*x)))
    M=[]
    for T0 in [x*Y**12,x*Y**11]:
        L0,_=forms((x**26-1)*X*Y**2+z*T0)
        M.append([jc(f)for f in L0[3:6]])
    M.append([coeff(coeff(f,2,3),1,1)for f in L[3:6]])
    print('E final small-root columns',M)
    assert M==[[12,3,5],[6,12,8],[10,7,5]] and det(M)==3
end()

def centred_shift():
    # Write h=z, p=t, c=b. Extract the coefficient of each target Y^j
    # directly by binomial translation of x^(2k+1) / x.
    L=sum((comb(13,i)//13)*(-2*x*z+z**2)**i*Y**(13-i)for i in range(1,13))
    V=(x-z-1)*(Y-2*x*z+z*z)**12
    B=L*(Y**2+2*t*z*Y+b*z**2)+(2*b-6)*z**3*V
    out=[]
    for j in (12,11,10,9):
        v0=O
        for (i,r,s,k),a in B.to_dict().items():
            if i%2 and i>=2*j+1 and k<=15-j:
                v0+=int(a)*comb((i-1)//2,j)*t**r*b**s*z**k
        f=coeff(v0,15-j,3)
        assert v0==f*z**(15-j)
        out.append(f)
    assert out==[0,12*t+24*(2*b-6),6*b+4+264*(2*b-6),8*t+1760*(2*b-6)]
    assert out[1].compose(x,t,-4*t-4,z)==2*(t+1)
    print('shifted odd rows',out)
centred_shift()
