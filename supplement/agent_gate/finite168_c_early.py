"""Merged finite graph, family C, exact implicit coefficients."""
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


from itertools import permutations
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*f*det([r[:i]+r[i+1:]for r in A[1:]])for i,f in enumerate(A[0]))
def sol(A,b):
    return [det([r[:i]+[f]+r[i+1:]for r,f in zip(A,b)])for i in range(len(A))]
def modnone(f):return f
def gate(P,mod=modnone):
    # P is a dict, integer ordinary degrees.
    O=P[32]*0
    def red(x):return mod(O+x)
    def shift(f,n):return {i+n:t for i,t in f.items()}
    def add(f,g,w=1):return {j:red(f.get(j,O)+w*g.get(j,O))for j in set(f)|set(g)}
    def section(f,lo,hi):return {j:t for j,t in f.items()if lo<=j<=hi}
    def mul(f,g,low=0):
        h={}
        for i,x in f.items():
            if x:
                for j,y in g.items():
                    if i+j>=low and y:h[i+j]=h.get(i+j,O)+x*y
        return {i:red(x)for i,x in h.items()}
    def square(f):return mul(f,f)
    assert P.get(31,O)==0
    def square_root(P,n):
        S={n:P[2*n]}
        for i in range(1,n+1):
            S[n-i]=red((P.get(2*n-i,O)-sum(S[n-k]*S[n-i+k] for k in range(1,i)))/2)
        return S
    S=square_root(P,16)
    B=square_root(S,8)
    G=add(square(S),P,-1)
    J=add(square(B),S,-1)
    assert not any(t for j,t in G.items() if j>=16)
    assert not any(t for j,t in J.items() if j>=8)
    L={}
    R=section(G,0,12)
    for j in range(4,-1,-1):
        t=R.get(j+8,O)
        R=add(R,shift(B,j),-t)
        if j:L[j]=t
    Q=square(L)
    Q=add(Q,B,-Q.get(8,O))
    F=[J.get(7,O),G.get(15,O),G.get(14,O),G.get(13,O),L[3],R.get(7,O)]
    V=[[x.get(i,O) for x in [J,R,Q]] for i in [6,5,3]]
    return F,V,[L[i]for i in [4,3,2,1]]


from flint import nmod_mat,fmpq_mpoly_ctx,fmpq_mat
p=13
R=fmpq_mpoly_ctx.get(('h','u','V','z'))
h,u,V,z=R.gens()
O=h*0;I=h**0
def trunc(x,n):
    d={}
    for m,c in x.to_dict().items():
        if m[0]+m[1]>n:continue
        y=m[2]-m[3]
        k=(m[0],m[1],max(0,y),max(0,-y))
        d[k]=d.get(k,0)+c
    return R.from_dict(d)
def all_f(V,H,U,B1,B0,G,X,n):
    # y=x+h, M(y-h)=Y³+X Y²+V Y+C+y(26hY²+B1Y+B0)
    mod=lambda t:trunc(t,n)
    k=1+H; Y1=k*k-1
    C=mod(-(U+G)/2-Y1**3-X*Y1**2-V*Y1-k*(26*H*Y1**2+B1*Y1+B0))
    m={6:I,5:26*H,4:X-3,3:B1-52*H,2:3-2*X+V,1:26*H-B1+B0,0:C-V+X-1}
    F={i:O for i in range(33)}
    def addR(k,B):
        for j in range(k+1):
            v=comb(k,j)*(-1)**(k-j)
            for i in range(2*j+1):
                if (2*j-i)>n:continue
                z=mod(v*comb(2*j,i)*(-H)**(2*j-i))
                for l,a in B.items():
                    if a:F[i+l]+=mod(a*z)
    addR(13,m)
    addR(12,{1:U,0:-(H+1)*U})
    for j in range(13):
        for i in range(2*j+2):
            if 2*j+1-i>n:continue
            t=13*comb(12,j)*(-1)**(12-j)*comb(2*j+1,i)
            F[i]+=mod(G*t*(-H)**(2*j+1-i)/(2*j+1))
    f,t,l=gate(F,mod)
    return [f[i]for i in (2,0,3,4,1,5)],t
def series(V,n):
    # V is an unscaled parameter
    state=[O,O,O,O]
    f,t=all_f(V,O,O,*state,1)
    assert not any(f)
    def diff(i):
        s=state.copy()
        s[i]=h
        return [f//h for f in all_f(V,O,O,*s,1)[0][:4]]
    M=[list(x)for x in zip(*[diff(i)for i in range(4)])]
    D=det(M)
    print("det",D)
    for j in range(1,n+1):
        r=all_f(V,D*D*h,D*D*u,*state,j)[0][:4]
        for i,w in enumerate(sol(M,r)):
            assert not w%D
            state[i]-=w//D
    A,T=all_f(V,D*D*h,D*D*u,*state,n)
    assert not any(A[:4])
    return A,T,state,D
def cf(f,k,l):
    return R.from_dict({(0,0,*m[2:]):a for m,a in f.to_dict().items()if m[:2]==(k,l)})
def red(f,p=13):
    X=Poly([0,1],p)
    return sum((int(a.p)*pow(int(a.q),-1,p)*X**m[2]for m,a in f.to_dict().items()),X*0)

A,T,state,D=series(V,3)
r,t=A[4:]
S=cf(r,1,1)*t-cf(t,1,1)*r
X=Poly([0,1],13)
print("D mod p",red(D))
print("r11,r02",red(cf(r,1,1)),red(cf(r,0,2)))
print("corrected F25 cubic on u=5Vh",red(sum(cf(S,3-i,i)*(5*V)**i for i in range(4))))
assert red(D)==4*X**9
assert not trunc(r,1) and not cf(r,2,0)
assert not trunc(S,2) and not cf(S,3,0)
assert red(cf(r,1,1))==5*X**38 and red(cf(r,0,2))==12*X**37
assert red(sum(cf(S,3-i,i)*(5*V)**i for i in range(4)))==10*X**95
print('Exact lower coefficients and cubic contradiction checked.')

def exact_gate():
    c,w,e=z,u,h
    base=[(I,16,0),(V,14,0)]
    def derive(terms):
        P={}
        for coeff,k,d in base+terms:
            for i in range(k+1):P[2*i+d]=P.get(2*i+d,O)+coeff*comb(k,i)*c**(k-i)
        F,T,_=gate(P,lambda f:f%(e*e))
        return [f.derivative(0)for f in F],[(4*w*w*a-4*w*b+d).derivative(0) for a,b,d in T]
    f,g=derive([(35*V**2*e,10,1),(-48*e,14,1)])
    d=(5*V**4-64*w)*(7*V**4+64*w)/20480
    assert not any(f) and g==[0,35*V**2*d,70*c*V**2*d]
    f1,g1=derive([(e,13,0)])
    f2,g2=derive([(e,11,0)])
    assert f1[2]==5*V**3/16 and f2[2]==-3*V**2/8
    assert f1[2]*g2[0]-f2[2]*g1[0]==f1[2]*d
    print('Exact D10 and f18,K1 coupling passed')
exact_gate()
