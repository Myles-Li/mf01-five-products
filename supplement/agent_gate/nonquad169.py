"""Exclude non-even quadratic-times-square at infinity, both ordinary and collision cases."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
    raise RuntimeError("enable assertions")
from frob_square import quad_obst,product_poly
from agent_gate.finite169 import gcd_all,det
from flint import nmod_mpoly_ctx
T=nmod_mpoly_ctx.get(('b','t'),13);b,t=T.gens()
I=t*0+1;O=0*t
F,j,E,M,L,last=quad_obst(I,b,t,O)
_,_,_,S,N,proj,_=quad_obst(I,b,t,O,'direct')
d,h,_=proj([O]*25+[I])
A=[r+[x]for r,x in zip(M,d)]
cols=list(L)+[h]
avoid=t*((b-t)**2+t)
def clean(f):
 while f:
  g=avoid.gcd(f)
  if g.is_constant():break
  f=f//g
 return f
piv=[(-1)**i*det([r[:i]+r[i+1:]for r in A])for i in range(6)]
ll=[sum(x*r for x,r in zip(w,piv))for w in zip(*cols)]
v=last(ll)
d1,d2=[clean(x-v[0]*e)for x,e in zip(v[1:],E[1:])]

par=[j[i]-E[i]*j[0]for i in (1,2)]
assert F.resultant(par[0],1).gcd(F.resultant(par[1],1))==(b+3)**4
assert gcd_all([f.subs({'b':10}) for f in [F,*par]])==t**4
assert F.resultant(d1,0).gcd(F.resultant(d2,0))==t**6
print("Generic case: resultant gcd = t^6")
p=b*b+2*b+7
T0=3*b+11
root=2*b+11
D=-1-root
def pol(k):
 f=[I]
 for x,n in ((-root,16-k),(root,14),(-D,2)):
  for _ in range(n):
   f=product_poly(f,[x,I])
 return proj(f)
def at(f):return f.compose(b,T0)%p
C=[0,2,3,4,5]
n=[pol(i) for i in (9,10)]
R=[[at(r[i])for i in C]+[at(h[0][j])for h in n]for j,r in enumerate(A)]
K=[[at(f)for f in cols[i]]for i in C]+[[at(f)for f in h[1]]for h in n]

assert F.resultant((b-t)**2+t,1)==3*b*b*p
assert (F-(2*b-2)*t-2*b*b)%((b-t)**2+t)==0
assert all(p(i,0)for i in range(13))
assert F(0,-1) and not at(F)
assert not (root*root+T0)%p and not (root*D-b)%p
assert (root*(root-D)*(root+D))%p
assert det([r[:5]for r in R])%p==11*b+12
def ker(k):
 H=[row[:5]+[row[k]]for row in R]
 y=[(-1)**i*det([row[:i]+row[i+1:]for row in H])%p for i in range(6)]
 return y[:5]+([y[5],O]if k==5 else [O,y[5]])
p1=ker(5);p2=ker(6)
def equ(z):
 ll=[sum(x*r for x,r in zip(w,z))for w in zip(*K)]
 v=list(map(at,last(ll)))
 return [(v[k]-v[0]*at(E[k]))%p for k in (1,2)]
a1,a2=equ(p1);c1,c2=equ(p2)
b1,b2=equ([x+y for x,y in zip(p1,p2)])
b1=b1-a1-c1;b2=b2-a2-c2
res=((a1*c2-c1*a2)**2-(a1*b2-b1*a2)*(b1*c2-c1*b2))%p

for z in [p1,p2]:
 assert all(not sum(f*w for f,w in zip(row,z))%p for row in R)
assert (a1,b1,c1,a2,b2,c2)==(12*I,10*I,12*b+6,2*b+11,b,12*b+7)
assert res==9*b+3
print("Collision at infinity: binary resultant =",res)
