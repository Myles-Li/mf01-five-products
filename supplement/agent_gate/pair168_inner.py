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

def sq(F):return F.compose(a,2*b+a*a/4,a*b+a**3/4,(b+a*a/2)**2)
ds=[sq(g) for g in d]
assert ds[5]==6*b*a*(a*a+10*b)
assert ds[6]==12*(a*a+10*b)*(a**4+a*a*b+3*b*b)
print("A at a=0", [int(g(0,1,0,0))for g in ds[2:7]],[int(g.derivative(0)(0,1,0,0))for g in ds[2:7]])
assert [int(g(0,1,0,0))for g in ds[2:7]]==[7,0,8,0,9]
assert [int(g.derivative(0)(0,1,0,0))for g in ds[2:7]]==[0,10,0,8,0]
# h_i normalized by h10 and additional t for odd indices
m={9:8,10:1}
for i in range(11,15):
    m[i]=(-m[i-2]-6*m[i-1]*(i%2))%13
print('A first moments',m)
r3=(m[13]+7*m[11]+10+8*8)%13
r2=(m[14]+7*m[12]+8)%13
assert (r3,r2)==(9,2)
J=[11,9,8]
Q=[(2*6*3-36*7)%13,(-2*6*6-72*7)%13,8]
assert Q==[5,9,8]
z=(r3+6*r2)%13
assert z==8
p2=-2**17*r2;p3=-2**17*(r3+8*r2);n3=-2**17*z
e3=(p2-p3+n3)*pow(4,-1,13)%13
e5=(7*(p3-n3)-e3)*pow(10,-1,13)%13
e6=(p3+n3-p2)*pow(16,-1,13)%13
E=[e6,e5,e3]
def cr(x,y):return x[0]*y[1]-x[1]*y[0]
R0=(cr(J,Q)**2-4*cr(J,E)*cr(E,Q))%13
print("three columns",J,E,Q,"res",R0)
assert E==[3,5,3] and R0==1
# normalized negative exact square point derivative
assert h[9].derivative(1)(-2,-3,2,0)+h[9].derivative(2)(-2,-3,2,0)*2!=0
