"""Exclude L=0 in the three ordinary charts mod 13. Use --plain to replay without AVX2 operations."""
import argparse,subprocess
if not __debug__:raise RuntimeError("enable assertions")
from frob13 import write13
from lastgate import forms,nmod_mpoly_ctx
from math import comb
def data_gen(r):
 T=nmod_mpoly_ctx.get(('z','a','b','c','d','e','g'),13)
 z,a,b,c,d,e,g=T.gens()
 Q=[z**0,a,b,c,d,e]
 P=[sum((v*comb(14+r,i-j)*(-z)**(i-j)for j,v in enumerate(Q)if 0<=i-j<=14+r),0*z)for i in range(33)]
 P[6]+=g;P[19]-=2*g*z**13
 F,L,J,E,q=forms(P)
 return T,F,L,J,E,q,P
wt=(1,1,2,3,4,5,6)

def conv(X,Y,j):return sum(X[i]*Y[j-i]for i in range(max(0,j+1-len(Y)),min(j+1,len(X))))
def prod(X,Y,m):return [conv(X,Y,j)for j in range(m+1)]
def root(W,m):
 H=[W[0]]
 for j in range(1,m+1): H.append(((W[j]if j<len(W)else 0)-conv(H,H,j))/2)
 return H

def constraints(k):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 W=P[:7+k];I=z**0
 h=root(P,16)
 V=[I]
 for _ in range(5):V=prod(V,W,7)
 R=9*h[1]/4
 D7=conv(V,[2*(3-j)*h[j]for j in range(4+k)],7)
 H=(2*V[2] if k>=2 else 0*z)+(2*R*V[1]if k==3 else 0*z)
 K=[sum((3-j)*h[j]*comb(15-j,i)*z**(15-j)for j in range(4+k,16))for i in range(k)]
 G8=conv(h,h,24)-P[24]
 if k==1:
  A=2*h[5]*z**10
  extra=[6*h[6]-9*h[1]*h[5],D7,K[0]]
 elif k==2:
  A=K[0]
  extra=[2*R*D7+12*h[6]*V[2],3*K[0]+K[1],2*R*A-6*h[6]*z**10,z**10*D7+H*A]
 else:
  A=4*K[0]+K[1]
  extra=[6*K[0]+4*K[1]+K[2],z*(3*K[0]+K[1])+R*A,z**10*D7+H*A]
 extra+=[G8-g*z**3*A]
 return T,extra+list(F.values())+[L[i]for i in (0,2,3)]

def check(k,plain):
 T,eq=constraints(k)
 assert all(eq)
 tag="tmp/genlow"+str(k)+".txt"
 write13(tag,eq,wt)
 exe="tmp/lowcheck13.exe"if plain else "tmp/lowrank13.exe"
 end=(29,32,34)[k-1]
 lines=subprocess.check_output([exe,tag,"6",str(end),"1","123456","6","eg"],text=True).splitlines()
 expected=("zero monomial exponents z,e,g 17 0 1","zero monomial exponents z,e,g 19 0 1","unit at weight 31")[k-1]
 for row in lines:print(k,row,flush=True)
 assert lines[-1]==expected

if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--plain",action="store_true")
 p=parser.parse_args()
 for k in (1,2,3):check(k,p.plain)
 print("All three zero-quotient exclusions OK, plain =",p.plain)

