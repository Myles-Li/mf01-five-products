"""Check all three sum-27 reductions with equal endpoint values, k=1,2,3.
Use --cache only to replay local .rel files. Default regenerates the relations.
"""
if not __debug__:raise RuntimeError("enable assertions")
import argparse
from image_actions import data,actions
from flint import nmod_mat,nmod_poly
from frob_square import determinant
from frob13 import image_input
from lastgate import forms,nmod_mpoly_ctx
from math import comb
def data_equal(k):
 T=nmod_mpoly_ctx.get(('z','a','b','c','d','e'),13)
 z,a,b,c,d,e=T.gens()
 Q=[z**0,a,b,c,d,e]
 P=[sum((v*comb(14+k,i-j)*(-z)**(i-j)for j,v in enumerate(Q)if 0<=i-j<=14+k),0*z)for i in range(33)]
 F,L,J,E,q=forms(P)
 return z,e,F,L,J,E,q
wt=(1,1,2,3,4,5)

def first(k,cache):
 z,e,F,L,J,E,q=data_equal(k)
 tag="equalpole"+str(k)
 bound={1:62,2:62,3:65}[k]
 if not cache:image_input(list(F.values()),z**8*e*L[0],wt,bound,tag)
 p,n,s,K,_=data(tag)
 assert (p,n,s,max(K))==(13,6,33,bound)
 assert len(K[bound])=={1:8,2:98,3:136}[k]
 B,A=actions(tag,wt,max_weight=16)
 assert len(B)=={1:8,2:98,3:134}[k]
 x=nmod_poly([0,1],13)
 print('k',k,'dimension',len(B),'e charpoly',A[-1].charpoly().factor())
 if k==2:
  assert A[-1].charpoly()==x**98
  return
 if k==1:
  values=[-5,-3,-10,-8,-1]
  assert all(M.charpoly()==(x-w)**8 for M,w in zip(A,values))
  assert nmod_poly([1]+values,13)==(1-x)**5
  assert not L[0](1,*values)
  return
 assert A[-1].charpoly()==x**133*(x+1)
 I=nmod_mat([[int(i==j)for i in range(134)]for j in range(134)],13)
 C,m=(A[-1]+I).nullspace()
 assert m==1 and C[0,0]
 values=[int((M*C)[0,0]/C[0,0])for M in A]
 assert values==[10,10,4,7,12]
 assert not any(f(1,*values)for f in F.values())
 result=[[int(f(1,*values))for f in U]for U in [J,E,q]]
 assert result==[[9,1,8],[7,7,9],[6,3,5]] and determinant(result)%13==1
 print('remaining point',values,'det',determinant(result)%13)
def second(k,cache):
 z,e,F,L,J,E,q=data_equal(k)
 tag="equal2pole"+str(k)
 if not cache:image_input(list(F.values())+[L[0]],z**6*e*L[2],wt,59,tag)
 p,n,s,K,V=data(tag)
 assert (p,n,s,max(K))==(13,6,33,59)
 j={1:11,2:16,3:14}[k]
 assert V[(j,0,0,0,0,0)]=={}
 print('k',k,'zero relation at weight',j+s)

def direct():
 # Ascending order, monic long division, polynomial Laurent roots.
 x=nmod_poly([0,1],13)
 def sqrt(f):
  n=f.degree()//2;w=x**n
  for j in range(n-1,-1,-1):w+=((f-w*w)[n+j]/2)*x**j
  return w
 for k,Q in [(1,(x-1)**5),(3,x**5-3*x**4-3*x**3+4*x**2+7*x-1)]:
  P=x**(13-k)*(x-1)**(14+k)*Q
  S=sqrt(P);B=sqrt(S);G=S*S-P;J=B*B-S
  assert J.degree()<=6 and G.degree()<=12
  if k==1:
   assert not G
   continue
  L,E=divmod(G,B);L-=L[0];c=B[7]/2
  assert L[3]==c*L[4] and not E[7]
  def pi(f):
   h=f%B;return [int(h[i])for i in (6,5)]+[int(h[3]-c*h[4])]
  H=nmod_mat([pi(J),pi(E),pi(L*L)],13)
  assert H.det()==1
 print("direct Laurent roots and long division OK")
if __name__=="__main__":
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--cache",action="store_true")
 opt=parser.parse_args()
 direct()
 for k in [1,2,3]:
  first(k,opt.cache)
  second(k,opt.cache)
 print("Equal-endpoint relations OK:", "cached" if opt.cache else "regenerated")
