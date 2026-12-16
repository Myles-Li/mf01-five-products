"""Square quartic with nonvanishing scaled endpoints."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
    raise RuntimeError("enable assertions")
from frob_square import *
from itertools import combinations
T=nmod_mpoly_ctx.get(('a','b'),13);a,b=T.gens();I=a**0;O=a*0
D=[b,a,I]
M=product_poly(D,D)
V=[I]
for i in range(1,13):
 V.append(-sum(M[k]*b**(2*k-2)*V[i-k]for k in range(1,min(i,4)+1)))
V=[x*b**(24-2*i) for i,x in enumerate(V)]
K=[sum((M[i-2*t]*((-1)**(13-t)*comb(13,t)//13) for t in range(1,7) if 0<=i-2*t<=4),O) for i in range(13)]
def gcd(F):
 g=O
 for f in F:g=g.gcd(f)
 return g

U=[V[i]*K[j]-V[j]*K[i]for i,j in combinations([12,11,10,9],2)]
assert U[0]==5*a*(a+6*b+6)*(a-6*b-6)*(a*a-4*b)**5*b**13
for A in [6*(b+1),-6*(b+1)]:
 assert gcd([u.compose(A,b)for u in U])==b**13
assert gcd([u.compose(O,b)for u in U])==(b-2)*(b-1)**2*b**18
for B,k,F8 in [(1,9,10),(2,10,3)]:
 assert not any((V[i]*k-K[i])(0,B)for i in range(9,13))
 assert (V[8]*k-K[8])(0,B)==F8
assert K[9].subs({'b':0})==5*a
Z=[sum((M[i-2*t](2,1)*(comb(13,t)//13)*a**(13-t) for t in range(1,7) if 0<=i-2*t<=4),O) for i in range(13)]
assert gcd(Z[11:])==a**7
print("V and K verified")
from flint import nmod_poly,nmod_mpoly_ctx
from math import comb
x=nmod_poly([0,1],13)
W=sum((-1)**(13-i)*(comb(13,i)//13)*x**(2*i)for i in range(1,13))
H=sum((-1)**(12-i)*comb(12,i)*pow(2*i+1,-1,13)*x**(2*i+1)for i in range(6))
for B,k in [(1,9),(2,10)]:
 D=x*x+B;f=B*pow(11,-1,13)%13;al2=4*k*pow(B,26,13)*f%13
 print(B,f,al2)
 Z=D.xgcd(x**13)[1]
 U1=Z/2
 Nc=((2*D*U1)//x**13)
 q0=((W*D**2-U1**2*k*4*pow(B,26,13))//x**13)*Z%(x**13)/2
 def der(d):return (-2*U1*(U1*d*Z%x**13)*k*4*pow(B,26,13)-2*W*D*d)%x**13
 c=2*U1*q0-H-W*Nc

 assert al2==(8 if B==1 else 9)
 assert [[int(r[i]) for r in (der(x),der(x**3),c)]for i in (11,9)]==([[4,4,1],[4,5,7]] if B==1 else [[9,9,9],[9,8,3]])
from frob_square import *
T=nmod_mpoly_ctx.get(('u','t'),13);u,t=T.gens();o=0*u;I=o+1
F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
A=[o]*9+[u,I]
X,L,El=proj(A)
g12=-(X[4]-2*X[3])/(I*(6-18))
g11=-X[3]-9*g12
X,L,El=proj(A+[g11,g12])
assert not any(X)
Q=last(L)

def dd(m,n):return determinant([m,n,E])
R2=dd(j,Q)**2-4*dd(j,El)*dd(El,Q)
assert R2==10*u**4+7*u**2+8*u+2 and R2(6,0)==2
from frob_square import *
T=nmod_mpoly_ctx.get(('u','t'),13);u,t=T.gens();o=0*u;I=o+1
F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
A=[o]*8+[I,u,t]
X,L,El=proj(A)
g12=-(X[4]-2*X[3])/(I*(6-18))
g11=-X[3]-9*g12
X,L,El=proj(A+[g11,g12])
assert not any(X)
Q=last(L)
assert j==[o,o,I]
d,e,f=El;r,s,v=Q
D=determinant([j,[d,e,f],Q]);R=4*d*d*v-4*d*r*f+r*r



assert D.resultant(R,1).compose((1+6*u)/10,t).gcd(u*u-8)==I
for l in [3,10]:
 y=(-1-6*l)*pow(3,-1,13)%13
 H=D.subs({'u':y})
 for i in range(3):
    def d2(a,b):return a[i]*b[i-1]-a[i-1]*b[i]
    H=H.gcd((d2(j,Q)**2-4*d2(j,El)*d2(El,Q)).subs({'u':y}))
 assert H==(t if l==10 else I)
assert [int(p(10,0))for p in L]==[0,0,0,10]
assert [int(p(10,0))for p in El]==[7,11,12]
print("Only the root (B,c,G9/G8,G10/G8)=(2,-3,10,0) remains for the lift")
