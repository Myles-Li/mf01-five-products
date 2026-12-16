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

def ar(F):return F.compose(a,I,O,O)
dc=-ar(h[9].derivative(3))/10
db=-ar(h[10].derivative(3))/40
def resp(F):return ar(F.derivative(3))+dc*ar(F.derivative(2))+db*ar(F.derivative(1))
f,g,q=map(resp,[d[5],h[11],d[6]])
phi=-6*a**9-2*a**7+4*a**3
psi=-3*a**11+2*a**9-6*a**7+a**5-2*a**3
q0=5*a**10+8*a**8+3*a**4

r=resp(d[7])
# at c=9t, fixed h9,h10, derivative wrt eta
def dft(B):return 9*ar(B.derivative(2))
def der1(B):return dft(B.derivative(3))+dc*dft(B.derivative(2))+db*dft(B.derivative(1))
dc1=-der1(h[9])/10
db1=-der1(h[10])/40
def rr(B):return der1(B)+dc1*ar(B.derivative(2))+db1*ar(B.derivative(1))
f1=rr(d[5]);q1=rr(d[6])
print('f,q,g,r',f,q,g,r)
print("f1,q1",f1,q1)

def P(X):return X-X(0,0,0,0)
assert q==a*f and f.gcd(g)==a
assert f==2*a**5+12*a**3+a and g==7*a**7+a**5+2*a**3+6*a
assert r==8*a**5+6*a**3+2*a
assert f1==4*a**6+11*a**4+12*a**2+9 and q1==3*a**5+9*a**3
v=q0-a*phi
w=f*psi-g*phi
assert v.gcd(w)==a**4
assert f.gcd(phi)==a
assert f.gcd(6*(q1-a*f1)+54*g-2*r)==a
assert f.gcd(4*g+6*r)==a
assert v.gcd(4*w-6*phi*r)==a**4
print("gcd tests for nonzero A done")
# Read 13-responses at fixed h9,h10 through an independent expansion mod 169
def der13():
    x=Poly([0,1],169)
    W=[x**0,13*x,1+91*x*x,13*x+455*x**3]
    def mul(f,g):return [sum(f[j]*g[k-j]for j in range(max(0,k+1-len(g)),min(k+1,len(f))))for k in range(len(f)+len(g)-1)]
    def seq(W):
     M=mul(W,[comb(13,k)*(-x)**k for k in range(14)])
     h=[x**0]
     d=[x**0]
     for i in range(1,13):
        h.append((M[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        d.append((h[i]-sum(d[k]*d[i-k]for k in range(1,i)))/2)
     return h,d
    h,d=seq(W)
    W[2]-=(h[10]-h[10](0))/40
    W[3]-=h[9]/10
    h,d=seq(W)
    def conv(f):
     return Poly([(int(c)//13)for c in (f-f(0)).coeffs()],13)
    for F0,P0 in [(d[5],phi),(h[11],psi),(d[6],q0),(h[9],O),(h[10],O)]:
        p=conv(F0)
        assert sum((int(c)*a**i for i,c in enumerate(p.coeffs())),O)==P0
    print('responses mod 169 checked')
der13()
# Special direction A=0, b starts at 1+3eta+8eta^2
def spec(x):return x.compose(a,I+3*e+8*e**2,c,e)
def even(x):return x.compose(O,b,O,e)
def actual(x):return spec(even(x))%(e**3)
def odd(x):return spec(a*even(x.derivative(0))+c*even(x.derivative(2)))
assert actual(h[10])==8*I
assert actual(d[6])-3==7*e**2
assert actual(h[12]+4*d[2])-8==3*e**2
D=actual(d[6])-3
M=[odd(h[9])+1,odd(d[5])-4+2*D,odd(h[11])-9+5*(actual(h[12])-7)]
def lift(x):return x.compose(-9+a*e,I,9+c*e+b*e**2,e)%(e**3)
Z=[lift(f)for f in M]
print(Z)
assert Z[0]==10*c*e+e**2*(a+10*b+c)
assert Z[1]==12*c*e+e**2*(10*a+12*b+10*c+7)
assert Z[2]==c*e+e**2*(10*a+b+3*c+3)
for x in [5,-5]:
    ph,ps=int(phi(x,0,0,0)),int(psi(x,0,0,0))
    assert (11*(6*ph-ps)-72*6*ps)%13
print("A=0 checks passed")

def matrices():
    from flint import nmod_poly as N,nmod_mat as M
    x=N([0,1],13)
    Y=x*x-1
    K=Y**8;B=Y**4
    P=lambda s,i:(-2*Y**16//((s*x-1)**i))%K
    V=[P(1,9),P(-1,9),P(1,10),P(1,11),x**13%K]
    def row(f):
        l,r=divmod(f,B)
        return [int(f[i])for i in (15,14,13)]+[int(l[3]),int(r[7])]
    T=(x**13+1)*Y**3%K
    A=M([row(z) for z in V],13)
    k=M([row(-T)],13)*A.inv()
    U=T+sum(V[i]*k[0,i]for i in range(5))
    print("13th power correction",k,divmod(U,B))
    assert k==M([[5,3,6,6,11]],13) and divmod(U,B)==(10*x**2+2*x+3,x**6+9*x**5+10*x**4+9*x**3+3*x**2+6*x+12)
    L=9*(x**4-2*x*x)
    def fun(v):return int(4*v[6]+v[3])
    q=2*L*(10*x*x+2*x)
    assert fun(q)==11 and int(q[5])==10 and int(q[3])==6
    C=lambda s,i:(-2*Y**8//((s*x-1)**i))%B
    def red(f):return f-C(1,5)*f[7]/C(1,5)[7]
    J=[red(C(s,i))for s,i in [(-1,5),(-1,6),(1,6),(1,7)]]
    print("J projections",J)
    assert [fun(v)for v in J]==[4,12,0,1]
    assert [(int(v[5]),int(v[3]))for v in J[2:]]==[(1,11),(9,10)]
matrices()
