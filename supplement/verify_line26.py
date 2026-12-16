"""Endpoint orders (13,13) and (12,14). Check the exclusion of both zero
slopes of the fourth-root equation and the two leading cubic coefficients.
Run in MF-01. Option --global requires compiled border_rank.cpp.
"""
from functools import lru_cache
from pathlib import Path
from math import prod,comb
import sys
from lastgate import inputs,write,forms,run
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat,fmpq_poly,ctx
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
wt=(1,4,5,6,7)
def coefficients(a,h):
 if a==13:
  return (7*h**2/8-fmpq(400,23),35*h**3/48-401*h/23)
 assert a==12
 return (7*h**2/8+25*h/12-fmpq(1000,69),35*h**3/48+175*h*h/48-469*h/46+fmpq(208,69))
@lru_cache(None)
def core(a):
 R,_,P=inputs(a,26-a)
 h,b,c,d,e,u,v=R.gens()
 # Verify the derivative interpolation, including every unknown output coefficient.
 L=[(32-i)*P[i] for i in range(32)]
 for x,k in [(-1,a),(1,26-a)]:
  for j in range(k-1):
   assert not sum(t*comb(31-i,j)*x**(31-i-j) for i,t in enumerate(L[:32-j]))
 Q=[R.constant(1)]
 for j in range(1,10):Q.append(sum((5*i-4*j)*P[i]*Q[j-i]for i in range(1,j+1))/(4*j))
 f=4*Q[9]
 B=b+f.derivative("p7")*4/3
 C=c+f.derivative("p6")*4/3
 C=C.compose(h,B,c,d,e,u,v)
 assert (B,C)==coefficients(a,h)
 assert f.derivative("p6").derivative("p3")==R.constant(-1)*3/4
 assert all(m[-1]+m[-2]<=1 for m in f.monoms())
 A=fmpq_mpoly_ctx.get(tuple("hdeuv"))
 H,D,E,U,V=A.gens()
 J=(H,0*H,0*H,D,E,U,V)
 T=(H,B.compose(*J),C.compose(*J),D,E,U,V)
 W=[y.compose(*T) for y in P]
 F=forms(W)[0]
 assert F[9]*(-2)==f.compose(*T)
 assert not F[9].derivative("u") and not F[9].derivative("v")
 for k,i in ((18,3),(21,4)):
  poly=F[k].to_dict()
  m=tuple(3*int(t==i)for t in range(5))
  assert poly[m]==fmpq(-1,8)
 for k,g in F.items():
  for m in g.monoms():
   n=k-sum(x*y for x,y in zip(m,wt))
   assert n>=0 and (a==12 or n%2==0)
 return A,W,F
def upper(a,p=103,exe='line26avx'):
 A,W,F=core(a)
 path='tmp/line26_'+str(a)+'_'+str(p)+'.txt'
 w=wt
 if a==13:
  # Use h as homogenizer. The slot formerly holding h now codes z^2.
  w=(2,4,5,6,7)
  G={}
  for k,f in F.items():
   d={((k-sum(x*y for x,y in zip(m,wt)))//2,*m[1:]):c for m,c in f.to_dict().items()}
   assert len(d)==len(f)
   G[k]=A.from_dict(d)
  F=G
 write(path,F,w,p,h=1)
 s=run(path,w,81,h=1,exe=exe)
 Path(path[:-4]+'.log').write_text(s,encoding='ascii')
 print(p,a,s.splitlines()[-1],flush=True)
 assert s.strip().endswith('codimension at most '+str(6 if a==13 else 27))
def local(a,d0,u0,D):
 A,W,F=core(a)
 R=fmpq_mpoly_ctx.get(('h','z'))
 h,z=R.gens();zero=R.constant(0);one=zero+1
 sel=(9,18,19)
 # Extract those Taylor terms of F that are needed
 fs={}
 for k,f in F.items():
  q={}
  for m,c in f.to_dict().items():
   H,d,e,u,v=m
   n=k-sum(x*y for x,y in zip(m,wt))
   if a==13:assert not n%2
   if H+n+e+v>D:continue
   idx=(e,u,v)
   q[idx]=q.get(idx,zero)+c*d0**d*h**H*z**n
  fs[k]=q
 def tr(f,t):return R.from_dict({m:c for m,c in f.to_dict().items() if sum(m)<=t})
 def eval(Q,t):
  cache={(0,0,0):one}
  def V(m):
   if m not in cache:
    i=next(j for j in range(3)if m[j])
    n=list(m);n[i]-=1
    cache[m]=tr(V(tuple(n))*Q[i],t)
   return cache[m]
  return {k:tr(sum((v*V(m)for m,v in q.items()),zero),t)for k,q in fs.items()}
 m0=[0,u0,0]
 jac=[]
 from math import prod
 for k in fs:
  row=[]
  for i in range(3):
   value=0
   for m,v in fs[k].items():
    if not m[i]:continue
    value+=v.to_dict().get((0,0),0)*m[i]*prod(m0[j]**(m[j]-(i==j))for j in range(3))
   row.append(value)
  jac.append(row)
 B=fmpq_mat([jac[list(fs).index(j)]for j in sel])
 assert B.det()
 I=B.inv()
 q=[one*x for x in m0]
 assert all(not f for f in eval(q,0).values())
 for i in range(1,D+1):
  step=eval(q,i)
  q=[q[j]-sum(I[j,k]*step[t]for k,t in enumerate(sel))for j in range(3)]
 res=eval(q,D)
 assert all(not res[t] for t in sel)
 assert low(q[1]-u0)>=2
 return [v for k,v in res.items() if k not in sel],q
def low(f):
 return min([sum(m) for m in f.monoms()]+[1000])
def locrank(a,d,u,D):
  F,Q=local(a,d,u,D)
  step=4 if d==1 else 2
  mons=[(k-i,i)for k in range(1,D+1,step) for i in range(k+1)if a==12 or not i%2]
  assert all(not (sum(m)-1)%step and (a==12 or not m[1]%2) for f in F for m in f.monoms())
  assert all(low(f)==(5 if d==1 else 3) for f in F)
  ix={t:i for i,t in enumerate(mons)}
  rows=[]
  for f in F:
   for r in range(0,D-low(f)+1,step):
    for j in range(0,r+1,2 if a==13 else 1):
     l=[0]*len(mons)
     for (x,y),v in f.to_dict().items():
      p=(x+r-j,y+j)
      if sum(p)<=D:l[ix[p]]=v
     rows.append(l)
  R=fmpq_mat(rows)
  actual=len(rows),len(mons),R.rank(),len(mons)-R.rank()
  print(a,d,actual,flush=True)
  return actual
def square():
 from flint import fmpq_poly
 from math import comb
 h=fmpq_poly([0,1])
 k=[fmpq_poly([1]),h,*coefficients(12,h)]
 b=[sum(comb(12,i-j)*comb(14,j)*(-1)**j for j in range(0,i+1))for i in range(27)]
 def prod(p,q,n=32):
  return [sum((p[j]*q[i-j]for j in range(max(0,i+1-len(q)),min(i+1,len(p)))),h*0)for i in range(n+1)]
 def square_root(X,n):
  Y=[1+0*h]
  for i in range(1,n+1):Y.append((X[i]-sum((Y[j]*Y[i-j]for j in range(1,i)),0*h))/2)
  return Y
 B=square_root(b,3)
 D=[1+0*h]
 T=square_root(k,3)
 for i in range(1,4):D.append(T[i]-sum(B[j]*D[i-j]for j in range(1,i+1)))
 P=prod(b,prod(D,D,6))
 assert P[:4]==k
 S=square_root(P,16)
 assert prod(S,S)==P
 F=4*square_root(S,9)[-1]
 assert F.degree()==9 and F.gcd(F.derivative()).degree()==0
 print('Nine distinct same-value square roots in the h parameter. Polynomial:',F,flush=True)
 return P,F
if __name__=='__main__':
 square()
 for a in (13,12):
  if a==13:
   assert locrank(a,1,0,9)==(12,9,5,4)
   assert locrank(a,10,50,3)==(3,3,1,2)
  else:
   assert locrank(a,1,0,13)==(45,32,21,11)
   assert locrank(a,10,50,7)==(27,20,13,7)
  if '--global' in sys.argv:upper(a)
  if '--second' in sys.argv:upper(a,79,'plain26')
 if '--global' not in sys.argv:print('Main global rank omitted')

