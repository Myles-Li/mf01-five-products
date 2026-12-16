"""Finite special fiber L=2 for k=1. Coefficients throughout are in F13."""
if not __debug__:raise RuntimeError("enable assertions")
from itertools import combinations
from frob_square import *
from verify_ordinary27_zero import root
def curve(a,b,c):
 A=(a-1)/2
 B=(-a-c)/4
 return (A*A+2*B)**2+B*B
def test(a,b,c):
 F,j,E,P,Q,X,Y,last=square_obst(a,b,c)
 o=a*0
 B=root([o+1,a,b,c],8)
 R=[(o+1)*(-1)**i for i in range(13)]
 L=[]
 for i in range(4):L.append(R[12-i]-sum(L[k]*B[i-k]for k in range(i)))
 w=[L[1]-B[1]*L[0]/2,R[7]-B[1]*R[8]-sum(L[i]*(B[5-i]-B[1]*B[4-i])for i in range(4))]
 return w[0].gcd(w[1]),w[0]*P[1]-w[1]*P[0]

def cubic():
 a,b=nmod_mpoly_ctx.get(('a','b'),13).gens()
 assert square_obst(a,b,-1-a-b)[0]==(a+3)*(a*a+10*a+2*b+2)*(a*a+11*a+9*b+10)*(a+7*b+8)**2
 for a,b,c in curves():
  assert not square_obst(a,b,c)[0]
  r,d=test(a,b,c)
  L=curve(a,b,c)
  assert (L-2).gcd(c*r*d.gcd(3+2*a+b))==1
 print('four cubic-square families over e=0 verified')
def quad():

 T=nmod_mpoly_ctx.get(('a','t'),13);a,t=T.gens();one=0*a+1;o=0*a
 b=-1-a
 F,j,E,S,M,proj,last=quad_obst(a,b,t,one,'direct')
 # Q=x (x²−x+(1+t)/4) (x+a/2)²
 B=(1+t)/4
 L=(B-a+a*a/4)**2+B*a*a/4
 A=[o]*26+[one]
 G=[A,[o]+A,[o]*13+[one],[o]*13+M,[one*(-1)**(i+1)for i in range(26)]]
 P,Qs,_=zip(*(proj(f)for f in G))
 V=list(zip(*P))+[(one,one,one/2,o,one/2)]
 minors=[determinant([r for s,r in enumerate(V)if s!=i]) for i in range(6)]
 C=F.resultant((t+(a+1)**2)*t*(t+1),1)
 u=F.resultant(minors[0],1)
 for d in minors[1:]:u=u.gcd(F.resultant(d,1))

 v=F.resultant(L-2,1).gcd(C*u)
 assert v
 while not v%a:v=v//a
 assert v==1
 k=minors[0].subs({0:0})
 for d in minors[1:]:k=k.gcd(d.subs({0:0}))
 assert (L.subs({0:0})-2).gcd(k*t*(t+1))==1
 print('quadratic-times-square families over e=0 verified')
def square():
 import verify_finite27_square as vs
 a,b=vs.a,vs.b
 F,j,G,L,E,last=vs.cols(12)
 D=[determinant([list(rr[:3])+[rr[4]]for rr in rows])for rows in combinations(G,4)]
 C=b*(1+a+b)
 U=F.resultant(C,2)
 H=F.resultant(D[0],2)
 for f in D[1:]:H=H.gcd(F.resultant(f,2))
 I=(a*a+2*b-2*a)**2+b*b-2*a*b
 assert H==1
 assert F.resultant(I-2,2).gcd(U)==1
 print('g=0 and e nonzero verified')
if __name__=='__main__':
 cubic()
 quad()
 square()

