"""Exceptional scaled double quadratic, two precision steps at b=6."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from frob_square import determinant
if not __debug__:
    raise RuntimeError("enable assertions")
from math import comb
from flint import nmod_mpoly_ctx
from frob_square import product_poly
T=nmod_mpoly_ctx.get(('u','v'),13)
u,v=T.gens();I=u*0+1;O=0*u
def rems(a,r,l):
 D=[I*a+u*r,I-u*a/6,u/6,O]
 V=[I*pow(a,-1,13)-u*r*pow(a,-2,13)]
 for i in range(1,13):
  V.append(-sum(V[i-j]*D[j]for j in range(1,min(i,2)+1))*V[0]%(u**2))
 W=[O if i%2 or not i else I*(-1)**(13-i//2)*(comb(13,i//2)//13)for i in range(13)]
 K=product_poly(product_poly(W,D),D)
 H=product_poly(V,V)
 return [((l+u*v)*h-k)%(u*u)for h,k in zip(H,K)]

for a in (2,11):
 R0=rems(a,0,12)
 assert not R0[11](0,0)
 def jac(r0,s0):
  G=rems(a,r0,12)
  return [int(f.derivative(0)(0,s0)) for f in (G[12],G[11]-7*u/2*G[10])]
 h=jac(0,0)
 j=[[x-r,y-r] for r,x,y in zip(h,jac(1,0),jac(0,1))]
 assert determinant(j)%13
 assert jac(10,a)==[0,0]
 G=rems(a,10,12)
 assert int(G[10](0,0))==12
 assert int(G[8](0,0))==6
 assert int((G[9]-a*G[10]/4)(0,0))==0
 assert int((G[9]-a*G[10]/4).derivative(0)(0,a))==12
 print("a",a,"Jacobian",determinant(j)%13)
from frob_square import *
T=nmod_mpoly_ctx.get(('r',),13);x,=T.gens();I=0*x+1;O=0*x
a=I;b=6+5*x;c=6*x
F,j,Et,pr,V=square_obst(a,b,c,'direct')
_,_,_,_,_,_,_,last=square_obst(a,b,c,True)
W=[[O]*k+[I]+[O]*(12-k) for k in (12,11,10,9,8)]
Z=[pr(f)for f in W]
K,L,Es=[z[0]for z in Z],[z[1]for z in Z],Et[:]
D2=product_poly([c,b,a,I],[c,b,a,I])
pr(D2+[O]*6)
M=Et[-1]
p=determinant(K[:2])
z=[r+t*(x/4+x*x)+u*5*x*x for r,t,u in zip(K[2],K[3],K[4])]
co=[determinant([K[1],z]),determinant([z,K[0]]),p,p*(x/4+x*x),p*5*x*x]
ll=[sum(r*s for r,s in zip(z1,co))for z1 in zip(*L)]
e=[sum(r*s for r,s in zip(z1,co))for z1 in zip(*Es)]
q=last(ll)
def d(A,B):return determinant([A,B,M])
R=d(j,q)**2-4*d(j,e)*d(e,q)

assert not F%x**3 and (R%x**3)==10*x*x
assert int(d(j,q)(0))!=0
print("Projected resultant",R%x**3)
