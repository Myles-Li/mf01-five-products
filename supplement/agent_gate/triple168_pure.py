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

from flint import fmpq_mpoly_ctx
R=fmpq_mpoly_ctx.get(('a','t','p','q','r'))
a,t,p,q,r=R.gens()
I=a**0;O=0*I
W=10
def tr(poly):
    return R.from_dict({m:v for m,v in poly.to_dict().items()if m[0]+2*m[1]<=W})
def calc(b,c,e,f,n=14):
    d=[I,a,b,c,e,I,f]
    h=[I]
    for i in range(1,n+1):
        if i<=6:h.append(tr(sum(d[k]*d[i-k] for k in range(i+1))))
        else:
            h.append(tr(-sum(h[k]*h[i-k] for k in range(1,i))/2))
            d.append(tr((h[i]-sum(d[k]*d[i-k] for k in range(1,i)))/2))
    return d,h
b=c=e=f=O
for it in range(20):
    d,h=calc(b,c,e,f)
    old=(b,c,e,f)
    b,c,e,f=map(tr,[b+(p*t**3-h[12])/12,c+(q*t*t-h[13])/12,e+(r*t-h[14])/12,3*t*d[7]-3*t*t*d[8]+t**3*d[9]])
    if old==(b,c,e,f):break
assert old==(b,c,e,f);print('fixed point after',it)
d,h=calc(b,c,e,f,20)
A=[O]*11+[tr(-2*h[i]-2*sum(h[j]*h[i-j] for j in range(11,i)))for i in range(11,21)]
Rem=A[:]
for i in range(11,16):
    for j in range(5,0,-1):Rem[i+j]=tr(Rem[i+j]-Rem[i]*d[j])
def nd(poly):
    return sorted(set(m[0]+2*m[1]for m in poly.to_dict()))[0]
def show(poly,n=0):
    wt=nd(poly)
    return wt,R.from_dict({m:v for m,v in poly.to_dict().items()if m[0]+2*m[1]<=wt+n})

for g0 in [h[11]]+d[6:11]+Rem[16:21]:
    print("initial",show(g0,2 if g0 in [h[11],Rem[16]] else 0))
assert show(h[11],1)[1]==-308*a**6/3

def red(x):return int(x.p)*pow(int(x.q),-1,13)%13
def lead(g,n,p0,q0,r0):
    return red(show(g,n-nd(g))[1](0,1,p0,q0,r0))
# from -2h15=8*b, h15=4. Then b=-1,a=5. H11..14 = -2^-1(54,12,8,42)
p0,q0,r0=7,9,5
v=lead(h[11],8,p0,q0,r0)
u=(-1-v)*pow(-308,-1,13)*3%13
print('h11',v,u)
r4=(lead(Rem[16],8,p0,q0,r0)+(-616*pow(3,-1,13))*u)%13
RR=[r4]+[lead(Rem[i],20*2-2*i,p0,q0,r0) for i in range(17,21)]
DD=[lead(d[i],20-2*i,p0,q0,r0)for i in range(6,11)]
print('R',RR,'D',DD)
from flint import nmod_poly as P,nmod_mat as M
X=P([0,1],13)
B=X**5*(X-1)**3
Y=(X-1)**3
Jn=(Y*P(DD[::-1],13))%(X**5)
print("jn",Jn)
J=-2*Y*Jn
E=P(RR[::-1],13)*(X-1)**12%(X**5)
L=X**4+5*X**3+5*X**2+10*X
Q=(L**2) % B
print("j",J,"E",E,"Q",Q)
for s in range(13):
 for n in range(13):
    Z=E+X**5*s+X**6*n
    if not Z.derivative()(1) and not Z.derivative().derivative()(1):
        E=Z
        print('E',E)
def col(P):
    return [int(P[6]),int(P[5]),int(P[3]+P[4]*3/2)]
A0=M([col(P)for P in [J,E,Q]],13)
print(A0,A0.det())

assert v==4 and u==6 and RR==[7,2,12,7,12] and DD==[6,3,6,2,5]
assert A0.det()==3
