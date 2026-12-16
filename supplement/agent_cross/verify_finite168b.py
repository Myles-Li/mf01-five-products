from pathlib import Path
import sys,ctypes,os
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if '__file__'in globals() and __file__!='<stdin>':sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from frob_square import quad_obst,parallel,product_poly,determinant
from flint import nmod_mpoly_ctx,ctx
from math import comb
ctx.threads=1
if not __debug__:raise RuntimeError()
T=nmod_mpoly_ctx.get(('t','a'),13)
t,a=T.gens();o=0*a;I=o+1
b=-1-a
F,j,E,S,M,proj,last=quad_obst(a,b,t,I,'direct')
assert not F%a
F=F//a
print('F',F.factor())
def common(F):
 h=o
 for f in F:h=h.gcd(f)
 return h
def trim(x,g):
 while x and x.gcd(g)!=1:x=x//x.gcd(g)
 return x
def res(f):return f.resultant(F,0)
assert common(map(res,parallel(E,j)))==(a+2)**8*a**24
V=[I*(-1)**(i+1)for i in range(26)]
K=[o if not k or k%2 else comb(13,k//2)//13*((-1)**(13-k//2)-t**(13-k//2)) for k in range(25)]
P=[[o]*26+[I],[o]*27+[I],[o]*13+[I],[o]*13+M,product_poly(K,M),V]
N,L,_=zip(*(proj(p)for p in P))
A=[[f%F for f in row]for row in zip(*N)]
v=[(-1)**k*determinant([r[:k]+r[k+1:]for r in A])%F for k in range(6)]
print('v',[(f.degrees(),len(f)) for f in v])
L0=[sum(h*w[i]for h,w in zip(v,L))%F for i in range(4)]
Y=last(L0)
R=[f%F for f in parallel(E,Y)]
print('R',[(f.degrees(),len(f))for f in R])
assert common(map(res,R))==(a+3)**4*(a+8)**4*(a+2)**8*(a*a+a+2)**12*(a+1)**34*(a*a+8*a+1)**42*a**228
print('res',common(map(res,R)).factor())
print('rank',common(map(res,v)).factor())
def div(f,g,p):
 d=g.degrees()[0]
 def lead(f,j):
  return sum((int(h)*a**k for (i,k),h in f.terms() if i==j),o)
 r=pow(13,p.degrees()[1])-2
 h=lead(g,d)**r%p
 assert (h*lead(g,d)-1)%p==0
 while f and f.degrees()[0]>=d:
  j=f.degrees()[0]
  f=(f-h*lead(f,j)*t**(j-d)*g)%p
 return f
def gcp(F,others,p):
 h=F%p
 for w in others:
  u=w%p
  while u:h,u=u,div(h,u,p)
 return h
for p,_ in common(map(res,R)).factor()[1]:
 if p==a:continue
 invalid=t*(t+1)*(t+(a+1)**2)
 for given in (parallel(E,j),R):
  h=gcp(F,given,p)
  print('point',p,'gcd',h)
  assert not div(invalid**4%p,h,p)
p=a*a+a+2;s=-1-a;w=-s*s
assert F.compose(w,a)==2*(a*a+a+2)*(a+1)**2*a**4
F,j,E,S,M,proj,last=quad_obst(a,b,w,I,'direct')
assert not F%p
def polar(k):
 H=[u%p for u in product_poly(S,S)]
 for _ in range(k):
  Q=[o]*(len(H)-1)
  for i in range(len(Q)-1,-1,-1):Q[i]=(H[i+1]+(Q[i+1]*s if i+1<len(Q)else o))%p
  assert not (H[0]+s*Q[0])%p
  H=Q
 return H
K=[o if not k or k%2 else comb(13,k//2)//13*((-1)**(13-k//2)-w**(13-k//2)) for k in range(25)]
P=[[o]*26+[I],[o]*13+[I],[o]*13+M,product_poly(K,M),polar(9),polar(10),V]
N,L,_=zip(*(proj(h)for h in P))
A=[[f%p for f in row]for row in zip(*N)]
def kernel(k):
 A1=[r[:k]+r[k+1:] for r in A]
 v=[(-1)**l*determinant([r[:l]+r[l+1:]for r in A1])%p for l in range(6)]
 v.insert(k,o)
 return v
v0=kernel(6);v1=kernel(5)
assert v0[5]==v1[6]==4*a+2
for h in (v0,v1):
 assert all(not sum(x*y for x,y in zip(r,h))%p for r in A)
print('v0',v0,'v1',v1)
v=[x+t*y for x,y in zip(v0,v1)]
Y=last([sum(h*w[i]for h,w in zip(v,L))%p for i in range(4)])
R=[f%p for f in parallel(E,Y)]
print('collision R',R,'res',R[0].resultant(R[1],0)%p)
assert R[0].degrees()[0]==R[1].degrees()[0]==2 and R[0].resultant(R[1],0)%p==10*a+6
