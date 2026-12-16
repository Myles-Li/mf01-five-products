"""Finite separate triple roots at nonzero centers. Columns and projection."""
from flint import ctx
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
from verify_triple13 import x,P,Y,S,B,M,col
from flint import nmod_poly,nmod_mat
from math import comb
d=nmod_poly([0,1],13)
m9=P(1,9)+P(-1,9)
m10=P(1,10)-P(-1,10)
basis=[m9,m10,x**13*M,x**13]
def row(g):
 t=col(g)
 return [t[i]for i in [0,2,3,4,7]]
BB=[row(g)for g in basis]
inv=nmod_mat([v[:4]for v in BB],13).inv()
def expand(g):
 v=row(g)
 w=list(map(int,(nmod_mat([v[:4]],13)*inv).entries()))
 return w+[(sum(y*z[4]for y,z in zip(w,BB))-v[4])%13]
def sumvec(W):return [sum(row,d*0) for row in zip(*W)]
def T():
 return sumvec([[v*comb(12,i)*d**(12-i)for v in expand(x*Y**i)]for i in range(13)])
def K():
 return sumvec([[v*(comb(13,i)//13)*d**(13-i)for v in col(Y**(3+i))]for i in range(1,13)])

def test_columns():
 from agent_five.triple169 import col as direct
 k=K()
 assert k[:5]==[0,3*d**9,0,0,0]
 assert k[5:7]==[9*d**10+4*d**9,6*d**11+8*d**10+9*d**9]
 assert expand(x**25)==[1,8,8,8,11]
 s=T()
 a,b,c,j,l=s
 assert a==3*d**9+9*d**7+10*d**6+5*d**5
 assert b==6*d**9+11*d**7+4*d**6
 assert c==4*d**9+4*d**7 and j==3*d**9+5*d**7
 assert l==4*d**9+12*d**8+8*d**7
 assert b.gcd(c)==d**6
 assert b.gcd(a)==d**5
 assert b.gcd(l)==d**6*(d+1)
 assert (a-9*b).gcd(l)==d**5
 g=lambda u:direct(u,True)[-1]
 H=x**13*M;J=x**13
 r=sum(g(x*Y**i)*comb(12,i)*d**(12-i)for i in range(13))
 assert g(H)==6 and not g(J) and r==7*d**3
 assert (r-c*g(H)-j*g(J)).gcd(b)==d**3
 D=Y-1
 K3=x*D**10*(12+8*D)*M
 q=expand(K3)
 assert (q[1],q[4])==(8,9)
 assert (int(b.derivative()(-1)),int(l.derivative()(-1)))==(3,9)
 assert (3*9-8*9)%13!=0
 for g0 in (x,x**3):
  assert expand(g0*D**13)==[0,0,0,0,0]
  assert not g(g0*D**13)
 print('First columns, tangent projection and cubic translation verified')
def test_large():
 from agent_five.triple169 import cubic,full,forms,Ctx,weight
 R=Ctx.get(('t','a','b','c','d'),13)
 t,a,b,c,d=R.gens()
 N=cubic(t*t*a,t**3*b,t*t*c,t**3*d)
 F,L,J,E,Q=forms(full(N))
 u=J[1]+J[0]*E[1]-10*F[9]
 r=J[2]+2*J[1]+J[0]*(2*E[1]+E[2])-10*F[9]
 g=r-2*(a+c)*t*t*F[9]-5*(a+c)*t*t*u
 assert not any(weight(t,g,j)for j in range(8))
 assert weight(t,g,8).compose(t,c*a,b,c,a*b)==6*c*(a*c**3+4*b*b+c**3)*(a-1)**3
 f=weight(t,g,9)
 # Tangent at a=c, b=d, direction (c,-d).
 sl=(c*f.derivative('a')-d*f.derivative('b')).compose(t,c,d,c,d)
 assert not sl%(d*d-4*c**3)
 print('Nonintegral-root terms 7,8,9 verified')
test_columns()
test_large()
from flint import nmod_mpoly_ctx as Ctx,nmod_poly
from math import comb
from itertools import combinations
from agent_five.triple169 import cubic,full,primary,forms,weight,col as direct
from verify_triple13 import x,M,P,Y
A=Ctx.get(('v','a','c','d'),13)
v,a,c,d=A.gens()
I=v**0
def cut(y):
 return A.from_dict({m:t for m,t in y.to_dict().items() if m[0]<=1})
def perturb(B,C):
 # value and first variation in the coefficient of K, truncated at v^1
 class D:
  def __init__(s,f,r):s.f=f;s.r=r
  def __add__(s,o):
   if type(o)!=D:o=D(o+0*v,0*v)
   return D(s.f+o.f,s.r+o.r)
  __radd__=__add__
  def __neg__(s):return D(-s.f,-s.r)
  def __sub__(s,o):return s+(-o)
  def __mul__(s,o):
   if type(o)!=D:o=D(o+0*v,0*v)
   return D(cut(s.f*o.f),cut(s.r*o.f+s.f*o.r))
  __rmul__=__mul__
  def __truediv__(s,c):return D(s.f/c,s.r/c)
 return [w.r for w in primary([D(cut(t),cut(u))for t,u in zip(B,C)])]
def vectors(l):
 N=cubic(a*v,v,c*v,l*v)
 B=full(N)
 K=[0*v for i in range(33)]
 for i in range(1,13):
  for j in range(i+1):K[26-2*j]+=comb(13,i)//13*d**(13-i)*comb(i,j)*(-1)**(i-j)
 C=[sum((N[j]*K[i-j]for j in range(min(7,i+1))),0*v) for i in range(32)]
 r=perturb(B,C)
 rr=primary(B)
 # last row corrected by L4*n/8, L4/13 = -9d^10
 r[-1]+=9*d**10*N[3]/8
 row=[d**9*weight(v,g,4)+9*weight(v,h,1)for g,h in zip(rr,r)]
 xgap=-(d+12)*(1-l)/2
 cm=12*(1+l)*d-xgap/(1-l)
 am=cm+xgap
 def sub(y):
  n=max(j+k for _,j,k,_ in y.monoms()) if y else 0
  assert n<=4
  return sum((int(z)*am**j*cm**k*d**(p+4-j-k)for (_,j,k,p),z in y.to_dict().items()),0*v)
 return [sub(y) for y in row]
def det(P):
 if len(P)==1:return P[0][0]
 return sum((-1)**i*y*det([p[:i]+p[i+1:]for p in P[1:]]) for i,y in enumerate(P[0]))
def verify(l):
 row=vectors(l)
 W=[direct(x*Y**i) for i in range(13)]
 T=[sum(t*comb(12,i)*d**(12-i)for i,t in enumerate(z))for z in zip(*W)]
 m9=direct(P(1,9)+P(-1,9))
 J=direct(x**13)
 mat=[m9,J,T,row]
 G=I*0
 for k in combinations(range(5),4):
  f=det([[r[i]for i in k]for r in mat])

  G=G.gcd(f)
 assert G==d**18*(d+3)
 print(l,'gcd',G.factor())
 def at(g):return int(g(0,0,0,-3))
 t0=[at(g)for g in T]
 resid=[at(g)*pow(-3,-13,13)%13 for g in row]
 m=nmod_mat([m9,J,t0,resid],13).transpose()
 ker,n=m.nullspace()
 assert n==1 and m.rank()==3
 assert [int(ker[i,0])*pow(int(ker[3,0]),-1,13)%13 for i in range(4)]=={3:[8,6,12,1],9:[6,11,9,1]}[l]
for l in (3,9):verify(l)
