"""Finite (12,14), inner pure shift; exact arithmetic checks."""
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

R0=b**3+10*c**2
assert [ev(f) for f in h[9:13]]==[10*c*R0,8*b**2*R0,b*c*R0,(7*b**3+10*c**2)*R0]
assert [ev(f) for f in d[5:7]]==[-b*c,3*b**3+6*c**2]
assert [int(f.derivative(3)(1,0,0,0)) for f in [*d[5:7],*h[9:13]]]==[10,10,7,7,7,7]
assert int(h[13](1,0,0,0))==6
print('Local terms mod 13', [ev(f)for f in [*d[5:7],*h[9:13]]])

def root(a,b,c,m=169,N=13):
    f=[1,13*a,b+91*a*a,c+13*a*b+455*a**3]
    W=[sum(f[k]*comb(13,i-k)*(-a)**(i-k) for k in range(0,min(3,i)+1)) for i in range(N+1)]
    h=[1];d=[1]
    for i in range(1,N+1):
        h.append(((W[i]-sum(h[k]*h[i-k] for k in range(1,i)))*pow(2,-1,m))%m)
        d.append(((h[i]-sum(d[k]*d[i-k] for k in range(1,i)))*pow(2,-1,m))%m)
    return h,d
H,D0=root(1,0,0)
assert H[9:13]==[13*i for i in [5,11,10,7]]
assert D0[5:7]==[13*i for i in [11,7]]
print('W0(1,0,0) mod 169',H[9:13],D0[5:7])
for v,target in [(0,0),(5,-1),(-5,1)]:
    H,D0=root(v,1,0)
    assert (D0[5]+pow(10,-1,169)*H[9]-13*target)%169==0
    print('phi',v,target)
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

expect=[
 ([8,8,1,0,0],[6,0,1,0,6]),
 ([2,2,0,1,0],[8,0,11,0,7]),
 ([3,3,7,8,0],[11,12,9,0,5]),
 ([9,9,6,5,0],[9,1,5,0,11]),
 ([5,3,6,6,11],[3,2,10])]
assert -P(1,13)/2==T
for ii,U0 in enumerate([P(-1,10),P(-1,11),P(1,12),P(-1,12),T]):
    m=M([row(-U0)],13)*A.inv()
    U=U0+sum(V[i]*m[0,i]for i in range(5))
    l,rem=divmod(U,B)
    print('Five-row response',m,l,rem)
    assert m==M([expect[ii][0]],13) and l==N(expect[ii][1],13)
    assert not rem if ii!=4 else [int(rem[j])for j in [6,5,3]]==[1,9,9]
# Integer version of the first row
from flint import fmpz_poly
X=fmpz_poly([0,1])
Y=X**2-1
def pol(s,i,w=16):
    z,r=divmod(-2*Y**w,(s*X-1)**i)
    assert not r
    return z%(Y**(w//2))
F=sum(pol(s,10)-5*pol(s,9) for s in [-1,1])
assert F==-2048*Y**6
print('Exact symmetric quotient',F//Y**4)
C5,C6=pol(1,5,8),pol(1,6,8)
assert int(C5[7])==-32 and int(C6[7])==-64
def local(F):
    return sum(int(F[j])*(-1)**j*(X+1)**j for j in range(F.degree()+1))
for i in [5,6]:
    f=local(pol(-1,i,8))
    assert int(f[3]-f[2])==-512*(1 if i==5 else 3) and not f[1]
print('Exact fourth-step integers',C5,C6)

from flint import fmpz_mpoly_ctx
R1=fmpz_mpoly_ctx.get(('x','a','h'))
xx,aa,tt=R1.gens()
def side(s):
    u=s*xx-1
    Q=u**2+14*aa*tt*u+(1+105*aa**2)*tt**2
    assert (u-tt*aa)*Q==u**3+13*aa*tt*u**2+(1+91*aa**2)*tt**2*u+(-560*aa**3-14*aa+13*aa+455*aa**3)*tt**3
    return Q
U=side(1)*side(-1)-(xx**2-(1+tt*aa)**2)**2
assert U-U.compose(0*xx,aa,tt)==2*tt*xx**2*(16*aa+tt+8*tt*aa**2)
print('Symmetric reference exact identity verified')
# Remaining numerical obstructions
assert (9*pow(100*6**4,-1,13))%13==3 and 8*5**2%13==5
assert 6*pow(100,-1,13)%13==5 and 61%13==100%13
assert (-2*(9-10)-12*(7+8*10))%13==11==(-8*10)%13
assert (2*10-2)%13==5
assert (7+4*10)%13==8
print('Two constraints on s^18 / 13^2:',3,5)
print('All checks passed')
