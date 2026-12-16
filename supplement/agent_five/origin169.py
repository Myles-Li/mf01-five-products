"""Finite origin after rescaling, tau<1/24, non-even M. Branch checks over F13."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import ctx
ctx.threads=1
if not __debug__:raise RuntimeError("enable assertions")
from frob_square import *
from itertools import combinations
from agent_gate.finite169 import gcd_all,det
T=nmod_mpoly_ctx.get(('d','t'),13)
d,t=T.gens()
I=t**0;o=t*0;b=d+t
F,j,E,S,M,proj,last=quad_obst(I,b,t,I,'direct')
def pcol(P):
 g,l,_=proj(P)
 W=I/2;A=2*I
 U=(S[14]-W*W)/2
 V=(S[13]-2*U*W)/2
 row=2*l[3]+(W-2*A)*l[2]+(A*(U-W*W/4)-V)*l[0]
 return g+[row],l
raw=[[o]*26+[I],[o]*27+[I],[o]*13+[I],[o]*13+M,[o]*2+M]
A,L=zip(*(pcol(u)for u in raw))
assert A[-1]==[o,o,o,o,8*I,o] and not any(L[-1])
def clean(f):
 g=t*(d*d+t)
 while f:
  u=f.gcd(g)
  if u.is_constant():break
  f=f//u
 return f
g=0*d;h=0*d
for rows in combinations(range(6),5):
 m=det([[r[i]for i in rows]for r in A])
 if not m:continue
 y=clean(m);g=g.gcd(y)
 h=h.gcd(y.resultant(F,1))

assert h==d
v=clean(det([list(r[:5])for r in A]))
assert v.subs({'d':0,'t':2}) and F.subs({'d':0})==10*t*(t-2)
assert F.resultant(parallel(E,j)[0],1).gcd(F.resultant(parallel(E,j)[1],1))==(d+3)**4
assert F.subs({'d':-3})==10*t*(t-2) and parallel(E,j)[0].subs({'d':-3,'t':2})
print("Generic quadratic chart: eliminant d and final exclusions")
W=nmod_mpoly_ctx.get(('b',),13);B,=W.gens();e=B**0;z=e*0
p=B*B+2*B+7;t0=3*B+11;s=2*B+11;w=-e-s
def ev(f):return f.compose(B-t0,t0)%p
def pol(k):
 T=[I]
 for v,n in ((-(2*b+11),16-k),(2*b+11,14),(1+2*b+11,2)):
  for _ in range(n):T=product_poly(T,[v,I])
 return T
A1,L1=zip(*(pcol(v)for v in [raw[0],raw[2],raw[3],raw[4],pol(9),pol(10)]))
assert det([list(map(ev,r))for r in A1])%p==11*B+9
assert not ev(F)
print("Collision: determinant 11B+9")
def square_check():
 for k,(a,b,c) in enumerate(inf_curves()):
  t,=a.context().gens();I=t**0;o=I*0
  F,j,E,proj,V=square_obst(a,b,c,'direct')
  E=square_obst(a,b,c)[2]
  N,L=proj(V)
  W=a/2; A=2*a
  U=(b-W*W)/2; D=(c-2*U*W)/2
  assert parallel(E,j)[0].gcd(parallel(E,j)[1])==[I,t**13][k]
  assert N[0]==[9*(t+4)**11*(t+7)**13,6*(t-1)**9*t**13][k]
  if k==1:
   assert N[0].subs({'t':-2})
   M=product_poly([c,b,a,I],[c,b,a,I])
   X,Y=proj([o]*4+M+[o]*2)
   A6,B6=proj([o]*6+M)
   R6=2*B6[3]+(W-2*A)*B6[2]+(A*(U-W*W/4)-D)*B6[0]
   assert X[1].subs({'t':-2})==10*I and not A6[0].subs({'t':-2})and R6.subs({'t':-2})==8*I
   assert (-I/4+8*I/3)!=o
  assert [v.subs({'t':9 if not k else 1})for v in N+L]==[o,[3,1][k]*I,o,o,o,o]
 for b in (0,6,10):
  F,j,E,proj,V=square_obst(I,b*I,o,'direct')
  E=square_obst(I,b*I,o)[2]
  assert not F
  if b:
   assert proj([o]*11+[b*I,-2*I])[0][0]
   continue
  assert parallel(E,j)==[o,I]
  N,L=proj([o]*9+[I,11+8*t,3+t,9+12*t+12*t*t+2*t**3])
  W=I/2;A=2*I
  U=-W*W/2;D=-U*W
  row=2*L[3]+(W-2*A)*L[2]+(A*(U-W*W/4)-D)*L[0]
  assert N[0]==5*t**3+4*t**2+5*t+6
  assert row==5*t**3+4*t**2+3*t+2 and N[0].gcd(row)==I
 print("Cubic square: smooth, zero constant, quartic multiple root")
square_check()

