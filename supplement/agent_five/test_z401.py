"""Check companion actions and their commutators at two true boundary fibres."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__:raise RuntimeError("enable assertions")
from agent_five.verify_z401 import take
from flint import nmod_mat,ctx
from math import comb
from functools import lru_cache
ctx.threads=1
def mat(a):return nmod_mat(a,13)
@lru_cache(1)
def load():
 cuts={};chain={};border={}
 for filename,where in (('z401.cert',chain),('border23.cert',border)):
  with (here/filename).open()as f:
   for _ in range(23 if where is chain else 29):
    i,j,k,*r=map(int,next(f).split())
    n=r.pop()
    m=i,j,k
    if where is chain:cuts[m]=r[0]
    v=take(f,n)
    for __ in range(7):
     for _ in range(int(next(f))):next(f)
    where[m]=v
   assert not f.read()
 return cuts,chain,border
def actions(A,B,D):
 cuts,chain,border=load()
 K=list(cuts)
 ids=[(t,m)for m in K for t in range(cuts[m])]
 idx={v:i for i,v in enumerate(ids)}
 assert len(ids)==401 and len(idx)==401
 def unit(j):
  row=[0]*401;row[j]=1
  return row
 def spec(p):return p.subs({'a':A,'b':B,'d':D}).to_dict()
 Z=[]
 for t,m in ids:
  if t+1<cuts[m]:
   Z.append(unit(idx[t+1,m]));continue
  x=[0]*401
  for h,v in spec(chain[m]).items():
   n=h[3],h[5],h[6]
   if h[0]==cuts[m] and n==m:assert int(v)==1;continue
   x[idx[h[0],n]]=-int(v)
  Z.append(x)
 Z=mat(Z).transpose()
 seed=mat([unit(idx[0,m])for m in K]).transpose()
 E=[]
 for x in range(3):
  data=[]
  for m in K:
   w=tuple(k+(i==x)for i,k in enumerate(m))
   rows={}
   if w in cuts:rows[0]=unit(idx[0,w])
   else:
    for h,v in spec(border[w]).items():
     n=h[3],h[5],h[6]
     if n==w:assert not h[0] and int(v)==1;continue
     t=h[0]
     rows.setdefault(t,[0]*401)[idx[0,n]]=-int(v)
   data.append(rows)
  T=seed*0
  for d in range(max(max(r.keys(),default=0)for r in data),-1,-1):
   T=Z*T+mat([r.get(d,[0]*401)for r in data]).transpose()
  # Assemble all columns using the z-chains.
  C=[None]*401
  for d in range(max(cuts.values())):
   for m,r in zip(K,T.transpose().tolist()):
    if d<cuts[m]:C[idx[d,m]]=r
   T=Z*T
  E.append(mat(C).transpose())
 ends=mat([unit(idx[cuts[m]-1,m])for m in K]).transpose()
 defect=[row for V in E for row in ((V*Z)*ends-(Z*V)*ends).transpose().tolist()]
 return ids,[Z,*E],mat(defect)
def inspect(A,B,D,point=None):
 ids,ops,R=actions(A,B,D)
 if point:
  z,c,e,u=point
  v=mat([[pow(z,t,13)*pow(c,i,13)*pow(e,j,13)*pow(u,k,13)%13 for t,(i,j,k)in ids]])
  for x,M in zip(point,ops):assert v*M==v*x
  assert (v*R.transpose()).rank()==0
 rows=R.tolist()
 while True:
  null,k=mat(rows).nullspace()
  if not k:break
  Y=mat(null.transpose().tolist()[:k])
  if k==1 and point:break
  r=401-k
  basis,rank=mat(rows).rref()
  V=mat(basis.tolist()[:rank])
  rows=V.tolist()
  for M in ops:
   Vx=V*M.transpose()
   if (Vx*Y.transpose()).rank():rows.extend(Vx.tolist())
  if len(rows)==r:break
 if point:assert k>=1
 print('W1,W2,H4',A,B,D,'remaining',k,flush=True)
 return k
def main():
 for seed in ((2,8,11,6,0,7),(10,10,4,7,12,0)):
  Q=[1,*seed[:5]]
  W=[sum(x*comb(4,i-j)*(-1)**(i-j)for j,x in enumerate(Q)if 0<=i-j<=4)%13 for i in range(7)]
  W[6]=(W[6]+seed[-1])%13
  H=[1]
  for i in range(1,5):H.append((W[i]-sum(H[j]*H[i-j]for j in range(1,i)))*7%13)
  inspect(W[1],W[2],H[4],(1,W[3],W[5],W[6]))
 inspect(1,1,1)
if __name__=='__main__':
 if sys.platform=='win32':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 main()

