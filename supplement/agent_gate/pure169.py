"""Degree-one residue obstruction to x^25 after renormalization."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
 raise RuntimeError("enable assertions")
from verify_ordinary27_zero import root
from lastgate import forms,nmod_mpoly_ctx
from itertools import product
from flint import nmod_poly
T=nmod_mpoly_ctx.get(('a','b','c','d','e','f'),13)
a,b,c,d,e,f=T.gens()
P=[a**0,a,b,c,d,e,f,a**0]+[0*a]*24
F,L,j,B,q=forms(P)
def split(X,m):
 D={}
 for t,c0 in X.to_dict().items():
  assert t[4]+t[5]<=m
  D.setdefault(t[4:],{})[t[:4]+(0,0)]=int(c0)
 return {k:T.from_dict(v)for k,v in D.items()}
J=split(F[9],1)
U=split(F[17],3)
V=split(F[18],3)
x=nmod_poly([0,1],13)
def lin(j):
 g,h,p=[j.get(i,0) for i in ((0,0),(1,0),(0,1))]
 if p: yield x,-pow(p,-1,13)*(x*h+g)
 elif h:yield x*0-g*pow(h,-1,13),x
 elif not g:
  for i in range(13):yield 0*x+i,x
ns=[0]*4
wins=[]
for abcd in product(range(13),repeat=4):
 w=abcd+(0,0)
 for r,s in lin({ij:int(P(*w))for ij,P in J.items()}):
  ns[0]+=1
  powers={ij:r**ij[0]*s**ij[1]for ij in U.keys()|V.keys()}
  def sub(M):
   return sum((int(c(*w))*powers[ij]for ij,c in M.items()),x*0)
  H=sub(U).gcd(sub(V)).gcd(x**13-x)
  for k,m in H.roots():
   vals=abcd+(int(r(k)),int(s(k)))
   ns[1]+=1
   if F[21](*vals) or F[25](*vals):continue
   ns[2]+=1
   h,l,p=[list(int(u(*vals))for u in v)for v in (j,B,q)]
   T=[4*h[i]*x*x-4*l[i]*x+p[i] for i in range(3)]
   if any(h) and T[0].gcd(T[1]).gcd(T[2]).degree()==0:continue
   ns[3]+=1
   wins.append((vals,int(F[19](*vals)),h,l,p))
print(ns,wins)

assert ns==[28561,2191,21,0] and not wins
