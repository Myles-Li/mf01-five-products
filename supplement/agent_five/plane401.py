"""Construct and verify a weighted 401 by 401 determinant with value nonzero at (1,1,1)."""
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter
from hashlib import sha256
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.test_z401 import actions,mat
if not __debug__:raise RuntimeError('enable assertions')
def weight(t):
 i,(c,e,u)=t
 return i+3*c+5*e+6*u
def base():
 ids,ops,_=actions(1,1,1)
 O=dict(zip((1,3,5,6),ops))
 sw=[weight(t)for t in ids]
 assert len(sw)==401 and sum(sw)==7843
 return O,sw
def generator(O,sw):
 tr=[]
 for (i,x),(j,y) in combinations(O.items(),2):
  for k,(v,row)in enumerate(zip(sw,(x*y-y*x).transpose().tolist())):
   if any(row):tr.append((v+i+j,(i,j,k),row))
 chosen=[];level={}
 for n in range(min(t[0]for t in tr),60):
  nexts=[x for x in tr if x[0]==n]
  for i,X in O.items():
   if n-i in level:
    inds=level[n-i]
    V=(mat([chosen[t][2]for t in inds])*X.transpose()).tolist()
    nexts.extend((n,(i,-1,t),r)for t,r in zip(inds,V))
  if not nexts:continue
  old=len(chosen);L=chosen+nexts
  M=mat([t[2]for t in L]).transpose()
  R,r=M.rref()
  piv=[next(i for i,v in enumerate(row)if v)for row in R.tolist()[:r]]
  assert piv[:old]==list(range(old))
  if r>old:
   level[n]=list(range(old,r))
   chosen.extend(L[i]for i in piv[old:])
  if r==401:break
 assert len(chosen)==401
 return [(n,*s)for n,s,_ in chosen]
def verify(O,sw,cert):
 assert len(cert)==401
 weights=[];cols=[]
 # Rebuild the products by applying the two maps to one column at a time.
 for n,i,j,k in cert:
  assert i in O
  if j<0:
   assert j==-1 and 0<=k<len(cols) and n==i+weights[k]
   v=O[i]*cols[k]
  else:
   assert j in O and 0<=k<401 and n==i+j+sw[k]
   e=mat([[int(t==k)]for t in range(401)])
   v=O[i]*(O[j]*e)-O[j]*(O[i]*e)
  weights.append(n);cols.append(v)
 det=mat([v.transpose().tolist()[0]for v in cols]).det()
 d=sum(weights)-sum(sw)
 assert d==8752 and det
 print('source weights',sorted(Counter(weights).items()))
 print('sum',sum(weights),'basis',sum(sw),'degree',d,'determinant at (1,1,1)',det)
def main():
 if sys.platform=='win32':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 O,sw=base()
 f=here/'plane401.cert'
 if '--save'in sys.argv:
  with f.open('w',encoding='ascii')as out:
   for row in generator(O,sw):print(*row,file=out)
 cert=[tuple(map(int,x.split()))for x in f.read_text().splitlines()]
 print('SHA256',sha256(f.read_bytes()).hexdigest())
 verify(O,sw,cert)
if __name__=='__main__':main()

