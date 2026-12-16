"""The exceptional direction p=z=g=0 with d=1. Work to order eleven."""
import os,ctypes,sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent))
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
from probe import *
from lastgate import forms
from math import comb
from flint import nmod_mpoly_ctx
U=nmod_mpoly_ctx.get(('p','z','t'),13)
p,x,t=U.gens()
I=x**0;O=0*x
def trunc(f,a=0,b=12):
 return U.from_dict({m:int(v)for m,v in f.to_dict().items()if a<=m[0]+m[1]<b})
def high(cc,ee,gg):
 A=[I,p+x,t*p*p,cc,I,ee]
 Y=[comb(17,i)*(-x)**i for i in range(18)]
 P=prod(Y,A,31);P[6]+=gg;P[19]-=2*gg*x**13
 def convn(B,D,j):
  return trunc(conv(B,D,j))
 def root(B,n):
  C=[I]
  for i in range(1,n+1):C.append(trunc((B[i]-conv(C,C,i))/2))
  return C
 S=root(P,16);B=root(S,8)
 G={i:trunc(conv(S,S,i)-P[i])for i in range(17,26)}
 J9=convn(B,B,9)-S[9]
 L=[]
 for i in range(4):L.append(trunc(G[20+i]-conv(B,L,i)))
 E=[trunc(G[20+i]-conv(B,L,i))for i in [4,5]]
 return {9:J9,17:G[17],18:G[18],19:G[19],21:trunc(L[1]-B[1]*L[0]/2),25:trunc(E[1]-B[1]*E[0])}
def local():
 s0=(0,0,0,0,1,0,0)
 for w in [9,18,19]:
  print(w,[int(F[w].derivative(i)(*s0))for i in [3,5,6]])
 C=E=G=O
 for i in range(1,12):
  V=high(C,E,G)
  E-=trunc(V[9],i,i+1)/2
  G-=trunc(V[18],i,i+1)/6
  C-=trunc(V[19],i,i+1)/11
 V=high(C,E,G)
 assert V[9]==V[18]==V[19]==0
 return V
if __name__=='__main__':
 V=local()
 for w,v in V.items():print(w,v)
