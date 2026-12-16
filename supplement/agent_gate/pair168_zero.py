"""Centered (12,14) perturbation at y^16+y^14. Exact linear and cubic calculations."""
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

R=T.get(('y','x','a','t'),13)
y,x,l,t=R.gens();I=y**0;O=0*I
def tr(f):
    f=(f%(x*x))+(f//(x*x))*(1+t*y)
    return f%(l**4)%(t*t)
def mul(*fs):
    g=I
    for f in fs:g=tr(g*f)
    return g
def coeff(f,n,m):
    return R.from_dict({(0,0,k,z):u for (i,j,k,z),u in f.to_dict().items()if i==n and j==m})
def rt(f,n):
    q=y**n
    for i in range(2*n-1,n-1,-1):
        for j in [1,0]:
            q+=coeff(f-mul(q,q),i,j)*y**(i-n)*x**j/2
    return q
def div(f,b):
    q=O
    for i in range(6,3,-1):
        for j in [1,0]:q+=coeff(f-mul(q,b),i,j)*y**(i-4)*x**j
    return q
def data(c,w,u):
    p=y**16+y**14+l*(1+x)*y**12+w*x*y**14+(u+x*c)*y**13
    s=rt(p,8)
    b=rt(s,4)
    g=mul(s,s)-p
    j=mul(b,b)-s
    v=div(g,b)
    return [coeff(g,7,1),coeff(g,6,1),coeff(g,7,0),coeff(j,3,1),coeff(v,1,1)]
C=W=A=O
for i in range(5):
    U=data(C,W,A)
    print(i,C,W,A,U)
    C-=U[0]/6;W-=U[1]/11;A-=U[2]/6

assert U==[O,O,O,5*l**3*t,l**3*t]
assert W==3*l+12*l**2+12*l**3
assert A==6*l**2*t+4*l**3*t and C==7*l**3*t
print('cubic t*lambda^3 responses confirmed')
from flint import fmpq_poly as R,nmod_mat
from math import comb
Y=R([0,1])
def root(p,n):
 z=Y**n
 for i in range(n-1,-1,-1):z+=(p-z*z)[n+i]*Y**i/2
 return z
P=Y**16+Y**14
S=root(P,8);B=root(S,4);G=S*S-P
U=G//B
def jac(j):
    # one perturbation y^j for the even response, or x times it for the odd one
    H=Y**j
    s=H//(2*S)
    b=s//(2*B)
    g=2*S*s-H
    j=2*B*b-s
    u,e=divmod(g-b*U,B)
    q=2*U*u-U[2]**2*b-2*U[2]*u[2]*B
    return [g[7],g[6],u[1],e[3],j[3],j[2],j[1],e[2],e[1],q[3],q[2],q[1]]
def mod(x):return int(x.p)*pow(int(x.q),-1,13)%13
def vec(j):return list(map(mod,jac(j)))

from flint import nmod_mat
from math import comb
idx=(13,11,9,7,5,3)
H=nmod_mat([[vec(k)[i] for k in idx]for i in (0,4,2,3,9)],13)
assert H==nmod_mat([[6,11,7,12,0,0],[2,6,0,0,0,0],[6,12,3,10,12,0],[6,7,2,10,10,12],[8,0,3,2,6,0]],13)
print('linear odd-index rows',H)
ev=(14,12,10,8,6,4,2)
V=nmod_mat([[vec(k)[i] for k in ev]for i in (1,5,10)],13)
assert V==nmod_mat([[11,6,11,7,12,0,0],[8,2,6,0,0,0,0],[3,4,10,7,7,6,0]],13)
print('linear even-index rows',V)
assert all(7*jac(12)[i]+8*jac(14)[i]==0 for i in [1,5,7,10])
assert [vec(k)[7] for k in ev]==[11,6,7,2,10,10,12]
assert 512*jac(12)[7]==69 and 4096*jac(14)[7]==-483
for j in ev:
    assert all(not jac(j)[i] for i in [0,2,3,4,6,8,9,11])
for j in idx:
    assert all(not jac(j)[i] for i in [1,5,7,10])
for j in [14,12,11,10,9,8,7,6,5,4,3,2,1]:
    print("deriv",j,vec(j))
assert vec(1)[8]==12
assert not any(vec(k)[6] or vec(k)[11] for k in (1,2,3))
assert H*nmod_mat(6,1,[10,1,1,0,0,0],13)==nmod_mat(5,1,[0,0,10,4,5],13)
assert int(nmod_mat([[6,11],[2,6]],13).det())==1
assert (6-11*2*pow(6,-1,13))%13==11
assert (12-11*6*pow(6,-1,13))%13==1
assert (11*1-5)%13!=0
assert [(vec(10)[i]-vec(14)[i])%13 for i in (5,10)]==[11,7]
assert [(9*vec(13)[i]+vec(11)[i])%13 for i in (0,4,9)]==[0,11,7]
# Interpolation coefficients with lambda=13*a^2*z
for j,expect in [(11,0),(10,6),(9,7)]:
    k=(-1)**(12-j)
    cj=comb(14,j)*comb(13-j,11-j)
    assert cj%13==0
    p=(k*(2*comb(12,j)+cj//13)*7)%13
    print('joint coeff',j,p)
    assert p==expect
assert [comb(6,j)%13 for j in [1,2,3,4,5]]==[6,2,7,2,6]
assert (2*7-1)%13==0
assert (7*6-6*7)%13==0
assert (7+3*2)%13==0
assert (11*7)%13==12
print('sole cancellation at a/t = 1/2: A11 vanishes, Q3 remains 12')
