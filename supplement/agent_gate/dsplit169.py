"""Finite double-split endpoint, both orders 13. Additional exact tests."""
from pathlib import Path
import sys,os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('enable assertions')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import nmod_mpoly_ctx,nmod_mat,nmod_poly as Poly
R=nmod_mpoly_ctx.get(('l','u','v'),13)
l,u,v=R.gens()
Phi=l**4+l**3+l*l+l+1
def J(a):return -2*a**8*(a*a+5*a-2)
def K(a):return -3*a**8*(a-1)**3
assert not (J(l*v)-J(v))%v**8 and not (K(l*v)-l*K(v))%v**8
A=((J(l*v)-J(v))//v**8)%Phi
B=((K(l*v)-l*K(v))//v**8)%Phi
r=A.resultant(B,2)%Phi
assert r==8*l**3+10*l*l+4*l+11 and r.gcd(Phi)==1
f,g=u*u+5*u-2,v*v+5*v-2
def double(N,m,n,p):
    return (N%p).resultant(n,2).resultant(m,1)%p
P=K(u)+l*K(v)
Q=K(u)-l*K(v)
C=2*Q*(u+l*v)**13+P*(u-l*v)**13
for h in (Phi,l-1):
 for m,n in [(f,g if h==Phi else u+v+5),(f,v),(u,g)]:
  for form in [P,Q,u-l*v,C]:
    assert double(form,m,n,h).gcd(h)==1
print('J zero and u=lambda v resultants checked')
assert J(u).derivative(1)==6*u**7*(u-1)**2
assert (K(u)-3*J(u)/4-7*u**9/4)%u**10==0
assert (l**3+3*l*l-3*l-1).gcd(Phi)==1
print('origin ninth coefficient and lambda != 1 obstruction checked')
from flint import nmod_poly as Poly,nmod_mat
x=Poly([0,1],13);Y=x*x-1;S=Y**8;B=Y**4
def col(f):
 g=f%S;l,e=divmod(g,B)
 return [int(w[i]) for w,i in [(g,15),(g,14),(g,13),(l,3),(e,7),(l,4),(l,2),(l,1),(e,6),(e,5),(e,3)]]
def P(i):return S**2//(x-(1 if i>0 else -1))**abs(i)
bases=[P(9),P(-9),P(-10),x**13*Y**3,x**13];C=nmod_mat([col(q)[:5]for q in bases],13).transpose().inv()

def correct(f):
 a=[int(b)for b in (-C*nmod_mat(5,1,col(f)[:5],13)).entries()]
 return a+col(f+sum(c*b for c,b in zip(a,bases)))[5:]
wave=lambda s:s*P(9*s)+5*P(10*s)
g0=4*Y**6
l0=4*Y**2
def second(s):
 f=(x-s)**2
 mix=2*(g0//f)-4*((wave(-s)//f)%S)
 return -2*11*P(12*s)+mix-(B//f)*l0

assert correct(P(11))==[8,1,12,1,11,3,4,2,0,9,9]
assert correct(P(-11))==[6,3,12,1,11,0,3,2,0,9,9]
assert correct(P(12))==[0,6,1,5,3,1,6,4,0,6,6]
assert correct(P(-12))==[12,8,12,8,10,4,0,9,0,7,7]
for f,h,v in [(-2*P(11),0,9),(2*P(-11),0,9),(second(1),1,12),(second(-1),1,12)]:
 c=correct(f)
 assert (8*(c[6]+2*c[5])-16*h)%13==v
print('correction table including even coordinates checked')
from verify_triple_d13 import roots,droot
from flint import nmod_poly as P,nmod_mat
x=P([0,1],13)
A=9;a=4;b=2
W=(1-x*A)**13*(1+a*x*x+b*x**3)
L=lambda p:[x**0*int(p[k])for k in range(15)]
h,d=roots(L(W))
M=[]
for z in [x**2*(1-A*x)**13,x**3*(1-A*x)**13,-x**4*(1-A*x)**12,12*x**5*(1-A*x)**11,-66*x**6*(1-A*x)**10]:
 dh=droot(h,L(z));dd=droot(d,dh)
 M.append([int(y[0])for y in (dd[5],dh[9],dh[10],dh[11],dh[12],dh[13],dd[6],dh[2],dh[3],dd[2],dd[3])])
C=nmod_mat(M,13).transpose();
for j in [3,4]:
 p=nmod_mat([r[:j]for r in C.tolist()[:j]],13)
 w=(p.inv()*nmod_mat([[-r[j]]for r in C.tolist()[:j]],13)).entries()
 z=list(map(int,(C*nmod_mat(5,1,w+[1]+[0]*(4-j),13)).entries()))
 assert z==([0,0,0,6,6,4,6,12,5,6,9] if j==3 else [0,0,0,0,6,8,9,0,2,0,1])
 print('moment',j-2,list(map(int,w)),z)
