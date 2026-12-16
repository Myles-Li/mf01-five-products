"""Check no extra order is gained on the finite sum-27 charts mod 13."""
if not __debug__:raise RuntimeError("enable assertions")
import argparse
from image_actions import actions,data
from frob_square import determinant
from flint import nmod_poly,nmod_mat
from frob13 import image_input
from lastgate import forms,nmod_mpoly_ctx
from math import comb
def overlap(k):
 T=nmod_mpoly_ctx.get(('z','a','b','c','d','g'),13)
 z,a,b,c,d,g=T.gens();I=0*z+1
 Q=[I,a,b,c,d]
 P=[sum((v*comb(15+k,i-j)*(-z)**(i-j)for j,v in enumerate(Q)if 0<=i-j<=15+k),0*z)for i in range(33)]
 P[6]+=g;P[19]-=2*g*z**13
 F,L,J,E,q=forms(P)
 return z,d,g,F,L,J,E,q
wt=(1,1,2,3,4,6)

def check(k,cache):
 z,d,g,F,L,J,E,q=overlap(k)
 tag="overpole"+str(k)
 if not cache:image_input(list(F.values()),z**11*d*g**3,wt,66,tag)
 p,n,s,K,R=data(tag)
 assert (p,n,s,max(K))==(13,6,33,66)
 if k!=2:
  j=32 if k==1 else 31
  assert not R[j,0,0,0,0,0]
  print("k",k,"zero relation at weight",s+j)
  return
 B,M=actions(tag,wt,max_weight=16)
 assert B==[(0,0,0,0,0)]
 v=[1]+[int(x[0,0])for x in M]
 assert v==[1,2,8,11,6,7] and not any(f(*v)for f in F.values())
 C=[[int(f(*v))for f in row]for row in [J,E,q]]
 assert C==[[9,7,4],[8,7,6],[6,2,5]] and determinant(C)%13==10
 print("k=2 coordinate",v,"determinant",determinant(C)%13)
def direct():
 x=nmod_poly([0,1],13)
 P=x**11*(x-1)**17*(x**4+2*x**3+8*x**2+11*x+6)+7*((x-1)**26-1)
 assert not P%(x**11) and not (P-P(1))%((x-1)**17)
 def root(f):
  n=f.degree()//2;w=x**n
  for i in range(n-1,-1,-1):w+=x**i*((f-w*w)[n+i]/2)
  return w
 S=root(P);B=root(S);G=S*S-P;J=B*B-S
 assert J.degree()<=6 and G.degree()<=12
 L,E=divmod(G,B);L-=L[0];c=B[7]/2
 assert not E[7] and L[3]==c*L[4]
 def pi(f):
  u=f%B
  return [int(u[6]),int(u[5]),int(u[3]-c*u[4])]
 H=nmod_mat([pi(J),pi(E),pi(L**2)],13)
 assert H.det()==10
 print("direct polynomial check OK")
if __name__=="__main__":
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--cache",action="store_true")
 opt=parser.parse_args()
 direct()
 for k in [1,2,3]:check(k,opt.cache)
 print("No-extra-order relations OK:", "cached" if opt.cache else "regenerated")
