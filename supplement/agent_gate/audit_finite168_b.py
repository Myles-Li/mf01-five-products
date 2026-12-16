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


R=T.get(('x','t','z'),13)
x,t,z=R.gens()
O=x*0;I=x**0
def divexact(f,g):
    q=f//g
    assert q*g==f
    return q
def tr(f):return f
def mul(*A):
    g=I
    for a in A:g=tr(g*a)
    return g
def powr(A,n):
    z=I
    while n:
        if n%2:z=mul(z,A)
        n//=2
        if n:A=mul(A,A)
    return z
def co(f,i,k=0):
    return R.from_dict({tuple(0 if j==k else v for j,v in enumerate(m)):a for m,a in f.to_dict().items()if m[k]==i})
def c(f,i):return co(f,i)
def stem(f):return divexact(f-f%x**13,x**13)
def root(S,n):
    # Leading monic S of degree 2n. Compute upper part by 7th power of reverse.
    top=sum(c(S,2*n-i)*x**i for i in range(n+1))
    Q=I
    for i in range(7):Q=mul(Q,top)%x**(n+1)
    B=sum(c(Q,i)*x**(n-i)for i in range(n+1))
    assert not divexact((mul(B,B)-S)-((mul(B,B)-S)%x**n),x**n)
    return B
def gate(S):
    B=root(S,8)
    a=c(B,7)/2
    def proj(H):
        H=tr(H-mul(c(H,8),B))
        return [c(H,6),c(H,5),tr(c(H,3)-a*c(H,4))]
    def div(X):
        L=tr(X//B)
        L-=c(L,0)
        R0=tr(X-mul(B,L))
        assert not tr(X%B-(R0-mul(c(R0,8),B)))
        return [tr(c(L,3)-a*c(L,4)),tr(c(R0,7)-2*a*c(R0,8))],L,proj(R0)
    J=mul(B,B)-S
    return c(J,7),proj(J),proj,div
def par(E,Q):return [tr(E[0]*Q[i]-E[i]*Q[0])for i in (1,2)]
def parent(D):return D**2
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3)]

def gcd(seq):
    h0=O
    for f in seq:h0=h0.gcd(f)
    return h0
def strip(f,g):
    while f and f.gcd(g)!=I:f=divexact(f,f.gcd(g))
    return f
W=sum(comb(13,i)//13*(-1)**(13-i)*x**(2*i)for i in range(1,13))
V=(x-1)*(x*x-1)**12
H1=sum((13*comb(12,i)*(-1)**(12-i)//13)*pow((2*i+1),-1,13)*x**(2*i+1)for i in range(6))

from itertools import combinations
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*v*det([r[:i]+r[i+1:]for r in M[1:]])for i,v in enumerate(M[0]))
def top(S,Q):
    R0=Q%S
    assert Q==(Q//S)*S+R0
    return [c(R0,j)for j in (15,14,13)],R0%x**13
a=z
def block(T,collision=False):
    D=x*x+a*x-1-a
    N=(x*x+T)*D**2
    S=(x*x+T)**7*D
    assert S**2-(x*x-1)**13*N==(T+1)**13*N
    F,j,proj,div=gate(S)
    F=divexact(F,a)
    E=proj(N)
    Wt=sum(comb(13,k)//13*T**(13-k)*x**(2*k)for k in range(1,13))
    Q=[x**26,x**27,x**13,x**13*N,(W-Wt)*N,V]
    if collision:
        Q=Q[:1]+Q[2:5]+[divexact(S**2,(x+a+1)**i)for i in (9,10)]+[V]
    cols=[];L=[]
    for val in Q:
        r,H=top(S,val)
        f,l,_=div(H)
        cols.append(r+f)
        L.append(l)
    return F,j,E,proj,cols,L
def minorvec(cols,mod):
    return [((-1)**i*det(cols[:i]+cols[i+1:]))%mod for i in range(6)]
def divide(f,g,p):
    k=g.degrees()[1]
    assert k>=0
    a0=co(g,k,1)
    h=a0**(13**p.degrees()[2]-2)%p
    assert (h*a0)%p==1
    while f and f.degrees()[1]>=k:
        j=f.degrees()[1]
        f=(f-h*co(f,j,1)*g*t**(j-k))%p
    return f

F,j,E,proj,cols,L=block(t)
assert co(F,4,1)==11
assert F.compose(x,t,-2*I)==11*t**4
g=gcd([F.resultant(l,1)for l in par(E,j)])
print('B j,e',g.factor())
assert g==(a+2)**8*a**24
v=minorvec(cols,F)
L0=sum(k*m for k,m in zip(v,L))%F
Rvals=[f%F for f in par(E,proj(L0**2))]
r=gcd([F.resultant(l,1)for l in Rvals])
print('B regular factors',r.factor())
for p,n in r.factor()[1]:
    if p==a:continue
    h=F%p
    for f in Rvals:
        q=f%p
        while q:h,q=q,divide(h,q,p)
    assert h and divide((t*(t+1)*(t+(a+1)**2))**4,h,p)==0
    print('factor',p,'t-gcd',h)
T=-(a+1)**2
f=a*a+a+2
F,j,E,proj,cols,L=block(T,True)
assert F==2*a**4*(a+1)**2*f
def ker(k):
    u=minorvec([[x%f for x in row]for row in cols[:k]+cols[k+1:]],f)
    u.insert(k,O)
    assert all(not sum(x*y for x,y in zip(r,u))%f for r in zip(*cols))
    return u
u,w=ker(6),ker(5)
assert u[5]==w[6]==4*a+2
L0=sum((j+t*k)*m for j,k,m in zip(u,w,L))%f
T0,T1=[z0%f for z0 in par(E,proj(L0**2))]
rho=T0.resultant(T1,1)%f
assert rho==10*a+6 and T0.degrees()[1]==T1.degrees()[1]==2
print("B collision",T0,T1,'resultant',rho)
