"""First reduction at the double root, balanced 169, including shift by g."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
    raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx
from verify_ordinary27_zero import root,conv
T=nmod_mpoly_ctx.get(('a','b','v'),13)
a,b,v=T.gens()
H=root([v**0,a,b,v],14)
U=[conv(H,H,15+i)for i in range(10)]

B=root(H,7)
L=[]
for i in range(4):L.append(U[3+i]-sum(L[k]*B[i-k]for k in range(i)))
j=[conv(B,B,i)-H[i]for i in (8,9,10)]
e=[U[i+3]-conv(B,L,i)for i in (4,5,6)]
q=[conv(L,L,i)for i in range(3)]
from agent_gate.finite169 import det,gcd_all
D=det([j,e,q])

assert not U[1]%v
for extra in [U[3],D]:
 m=(U[1]//v).resultant(U[2],2)
 n=(U[1]//v).resultant(extra,2)
 if extra==U[3]:
    n=n.gcd((U[1]//v).resultant(U[4],2))
 g=m.gcd(n)
 assert g==a*(a*a-4*b)**15
 for r,s in [(0,1),(1,10),(0,0)]:
    ff=[f.subs({'a':r,'b':s}) for f in (U[1]//v,U[2],extra)]
    if extra==U[3]:ff.append(U[4].subs({'a':r,'b':s}))
    assert not v**24%gcd_all(ff)
assert U[0].subs({'v':0})==8*a**13*(a*a-4*b)
assert U[2].subs({'v':0})==6*a**13*(a*a-4*b)**2
from frob_square import *
from agent_gate.finite169 import gcd_all
T=nmod_mpoly_ctx.get(('u','v'),13)
u,v=T.gens()
I=u*0+1;O=u*0
for ct in (6,10):
 a,b,c=I,I*ct,O
 F,j,Et,pr,V=square_obst(a,b,c,'direct')
 _,_,_,_,_,_,_,last=square_obst(a,b,c,True)
 W=[[O]*k+[I]+[O]*(12-k) for k in (12,11,10,9)]
 for cols in [W]:
  Et.clear()
  Z=[pr(f)for f in cols]
  K,L,Es=[z[0]for z in Z],[z[1]for z in Z],Et[:]
  p=determinant(K[:2]);assert p==(2 if ct==6 else 1)*I
  z=[x*u+y*v for x,y in zip(K[2],K[3])]
  co=[determinant([K[1],z]),determinant([z,K[0]]),u*p,v*p]
  assert all(not sum(x*r for x,r in zip(co,y))for y in zip(*K))
  ll=[sum(x*y for x,y in zip(z1,co))for z1 in zip(*L)]
  e=[sum(x*y for x,y in zip(z1,co))for z1 in zip(*Es)]
  q=last(ll)
  Fs=[determinant([j,e,q])]
  for i in range(3):
   r,s=(i+1)%3,(i+2)%3
   def d(x,y):return x[r]*y[s]-x[s]*y[r]
   Fs.append(d(j,q)**2-4*d(j,e)*d(e,q))
  if ct==6:assert gcd_all(Fs)==I

print("Outer W12,W11 and W12..W9 tests passed")
print("The x^25 term cannot survive either non-even double-root scaling")
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx
from math import comb
T=fmpq_mpoly_ctx.get(('a','b','z','g'));a,b,z,g=T.gens()
def red(x):return int(x.p)*pow(int(x.q),-1,13)%13
T0=nmod_mpoly_ctx.get(('a','b','z','g'),13)
def lift(f):return T0.from_dict({m:red(x)for m,x in f.to_dict().items()})
def poly(u,v,w):
 P=[0*a]*29
 for i in range(14):
  for j,q in enumerate([v,u,1+a*0]):P[2*i+j]+=q*comb(13,i)*(-z**2)**(13-i)
 for i in range(13):
  P[2*i+1]+=w*comb(12,i)*(-z**2)**(12-i)*13/(2*i+1)
 L=[0*a]*14+[0*a+1]
 def gap(i):return sum(L[j]*L[i-j]for j in range(max(0,i-14),min(i+1,15)))-P[i]
 for i in range(13,-1,-1):
  L[i]=-gap(i+14)/2
 return [lift(gap(j)/13)for j in range(12,2,-1)]

a0,b0,z0,g0=T0.gens()
assert poly(0*a,b,g*0)[0]==5*(b0+z0**2)**8
assert poly(2*a,a*a,g*0)[0]==2*(a0*a0-4*z0**2)*z0**14

from flint import nmod_poly
from verify_ordinary27_zero import conv
from verify_ordinary27_zero import root
def projin(Y,G):
 R=root(Y,7)
 jj=[conv(R,R,i)-Y[i]for i in (8,9,10)]
 L=[]
 for i in range(4):L.append(G[10-i]-sum(L[k]*R[i-k]for k in range(i)))
 ee=[G[10-i]-conv(R,L,i) for i in (4,5,6)]
 qq=[conv(L,L,i)for i in range(3)]
 return jj,ee,qq
def ds(q,w):return q[0]*w[1]-q[1]*w[0]
from flint import nmod_mpoly_ctx
Y0=nmod_mpoly_ctx.get(('u',),13)
u,=Y0.gens()
oo=0*u;ii=oo+1
for aa in (2,11):
 K=[oo]*3+[ii*int(f(aa,0,1,0))for f in poly(2*a,a*a,g*0)[::-1]]
 Y=root([ii,ii*2*aa,ii*aa**2+u],14)
 V=[conv(Y,Y,28-j).derivative(0).derivative(0).subs({'u':0})/2 for j in range(13)]
 G=[k*V[11]-K[11]*x for k,x in zip(K,V)]
 J,E,Q1=projin([ii,ii*aa]+[oo]*13,G)
 assert not G[11] and not G[12] and G[10]
 assert not E[0] and E[1] and Q1[0]
 assert V[11]*4==aa*ii
 Jd=projin(Y,G)[0]
 assert all(not f%(u**4)for f in Jd)
 print("r=2a, a",aa,"G10",G[10],"e6,e5",E[:2],"q6",Q1[0])

def j6vals(u,v,w):
 P=[0*a]*29
 for i in range(14):
  for j,q in enumerate([v,u,1+a*0]):P[2*i+j]+=q*comb(13,i)*(-z**2)**(13-i)
 for i in range(13):
  P[2*i+1]+=w*comb(12,i)*(-z**2)**(12-i)*13/(2*i+1)
 L=[0*a]*14+[0*a+1]
 def gap(i):return sum(L[j]*L[i-j]for j in range(max(0,i-14),min(i+1,15)))-P[i]
 for i in range(13,-1,-1):
  L[i]=-gap(i+14)/2
 K=[0*a]*7+[a*0+1]
 def gapk(i):return sum(K[j]*K[i-j] for j in range(max(0,i-7),min(7,i)+1))-L[i]
 for i in range(6,-1,-1):K[i]=-gapk(i+7)/2
 return [lift(gapk(i)/13)for i in range(6,3,-1)]

assert all(j6vals(2*a,a*a,0*g)[0](aa,0,1,0)==12 for aa in (2,11))
print("Reference J_6/13 checked")
