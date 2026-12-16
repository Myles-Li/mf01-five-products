"""Odd tail of the 169 AP chart and Taylor identities at the colliding endpoint."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import nmod_mat,ctx
ctx.threads=1
if not __debug__:raise RuntimeError("assertions required")
from agent_gate.infinite169 import tail,red
from flint import nmod_mpoly_ctx
from math import comb
Q,G=tail(True)
T=nmod_mpoly_ctx.get(('x','c','d','w'),13)
x,c,d,w=T.gens()
def convert(p):
 return sum((red(q)*x**i[0] for i,q in p.to_dict().items()),0*x)
def direction(j):
 ai=sum((25*pow(25-2*i,-1,13)*(-1)**i*comb(12,i)*comb(25-2*i,32-j)*(-x)**(j-7-2*i)
  for i in range((j-7)//2+1)),0*x)
 b=convert((G[4]+G[6]*0)/25)+c*convert(G[6]/25)
 h=0*x if j==7 else convert(Q[j,4])+c*convert(Q[j,6])
 return h+ai*(d-b)
U={j:direction(j)for j in range(7,18,2)}
P=U[9]+c*U[7]
D=-P.subs({'d':0})
K=P.derivative(2)
V={j:K*f.subs({'d':0})+D*f.derivative(2)for j,f in U.items()}
A=c**3*V[7];B=c*V[11];E=V[13]
F=12*A+8*B+7*E
R=A+7*B+8*E
H=3**5*c**5*V[7]+8*3**3*c**3*V[11]+5*3**2*c**2*V[13]+3*3*c*V[15]+7*V[17]
def coeff_even(j):
 def r(n):return -((x+1)**n+(x-1)**n)/n
 ai=sum((25*pow(25-2*i,-1,13)*(-1)**i*comb(12,i)*comb(25-2*i,32-j)*(-x)**(j-7-2*i)
  for i in range((j-7)//2+1)),0*x)
 return r(j-4)+c*r(j-6)+d*ai
def val60(w):
 vals={-5:[9,7,8,8,7],-6:[11,10,4,4,10]}[w]
 return vals[0]*c**5+sum(v*c**(5-(j-4)//2)*coeff_even(j) for j,v in zip((8,10,12,14),vals[1:]))
from flint import fmpq_mpoly_ctx
from math import comb
def orbit():
 R=fmpq_mpoly_ctx.get(('T','V','e'))
 T,V,e=R.gens()
 O=e*0;I=O+1
 def cut(f):
  return R.from_dict({m:q for m,q in f.to_dict().items() if m[2]<=2})
 def pwr(k,odd=0):
  a=[O]*32
  for j in range(k+1):
   if 32-2*j-odd<32:a[32-2*j-odd]=comb(k,j)*(-T)**(k-j)
  return a
 def vec(L):
  A=[sum((c*b for c,b in zip([I,V]+[l[0]for l in L],r)),O)
     for r in zip(pwr(16),pwr(14),*[pwr(q[1],q[2])for q in L])]
  def prod(X,Y,k):
   return cut(sum((X[j]*Y[k-j]for j in range(max(0,k+1-len(Y)),min(k+1,len(X)))),O))
  def root(X,d):
   S=[I]
   for i in range(1,d+1):S.append((X[i]-prod(S,S,i))/2)
   return S
  S=root(A,16);B=root(S,8)
  G=[prod(S,S,j)-A[j]for j in range(30)]
  J=[prod(B,B,j)-S[j]for j in range(14)]
  L=[]
  for j in range(4):L.append(G[20+j]-prod(B,L,j))
  E=[G[24+j]-prod(B,L,4+j)for j in range(6)]
  Z=[prod(L,L,j)for j in range(6)]
  return [J[9],G[17],G[18],G[19],L[1],E[1]]+[a for j in (2,3,5)for a in
    (J[8+j],cut(E[j]-E[0]*B[j]),cut(Z[j]-Z[0]*B[j]))]
 def layer(row,n):
  return [R.from_dict({(m[0],m[1],0):q for m,q in p.to_dict().items() if m[2]==n}) for p in row]
 def col(k,b):return layer(vec([(e,k,b)]),1)
 assert not any(layer(vec([]),0))
 def elim(a,b,i):
  return [q-a[i]*r/b[i]for q,r in zip(a,b)]
 def ck(v):
  assert not any(v[:6])
  for j in (6,9,12):
   assert v[j+1]==-V**4*v[j]/32
   assert v[j+2]==-35*V**8*v[j]/1024
 assert not any(col(12,0))
 R13=col(13,0)
 R14=col(14,1)
 assert all(7*V*p+8*q==0 for p,q in zip(col(12,1),R14))
 for k in (10,11):ck(elim(col(k,0),R13,2))
 ck(elim(col(10,1),R14,3))
 mix=layer(vec([(e,12,0),(7*V*e,12,1),(8*e,14,1)]),2)
 out=elim(mix,R14,3)
 ck([O if i in (2,6,7,8)else w for i,w in enumerate(out)])
 print("At the even reference and tangent, including the mixed derivative, exact")
orbit()
def checks():
 def small(p,n):
  return T.from_dict({m:q for m,q in p.to_dict().items()if m[0]+m[1]+3*m[2]<=n})
 Y=c-1
 assert small(D.compose(x,Y,d,w),3)==7*x**3+2*x*c*c
 assert small(F.compose(x,Y,d,w),3)==x**3+4*x*c*c
 assert small(R.compose(x,Y,d,w),3)==11*x**3+5*x*c*c
 assert small(H.compose(x,Y,d,w),3)==12*x**3+9*x*c*c
 assert small((c**3+10*(c*coeff_even(8)+coeff_even(10))).compose(x,Y,d,w),3)==c**3-x*x*c
 for w0 in (-5,-6):
  assert not small(val60(w0).compose(x,Y,d,w),4)
 B1=-2*c**4*V[7]+c*c*V[11]+2*c*V[13]+3*V[15]
 B2=-c*c*V[11]-6*c*V[13]+8*V[15]
 for a in (4,9):
  def subst(p,n):
   q=p.compose(x,a*x+4*x*x+w*x**3-1,d,w)
   assert all(m[0]>=n for m in q.monoms())
   return T.from_dict({(0,0,0,m[3]):v for m,v in q.to_dict().items()if m[0]==n})
  assert [subst(q,5)for q in (D,F,H,B1,B2)]==[4*a*w+10,8*a*w+6,5*a*w+4,9*a*w+9,6*a*w+4]
  assert all(subst(q,5).subs({'w':-4*pow(a,-1,13)}) for q in (B1,B2))
 print("Collision to order five OK")
 for row in ([3,10,3],[9,10,1]):
  assert nmod_mat([[12,8,7],row,[3**5,8*3**3,5*3**2]],13).det()
 Z=x
 d0=1+Z
 x0=-1-9*Z
 L=[a*d0+x0 for a in (1,8,2,3)]
 L=[L[0],Z**2*L[1],Z**3*L[2],Z**4*L[3]]
 f=12*L[0]+8*L[1]+7*L[2]
 g=1+6*Z+2*Z*Z
 assert f==8*Z*(Z+1)*g
 for b1,b2 in [([3,10,3,3],[5,9,1,0]),([9,10,1,8],[9,11,7,0])]:
  C=sum((u+(Z**2+2*Z)*v)*q for u,v,q in zip(b1,b2,L))
  assert C.gcd(g)==Z**0
 print("Remaining charts, normalized next coefficient OK")
checks()

