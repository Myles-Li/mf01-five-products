"""Weighted finite fibres over W1,W2,H4 for 170; prime field coefficients."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.ep18 import *
from agent_five.quartic5 import D7,P23,P24
from ordinary27_actions import mons,mul,deg,mat,proj
from verify_ordinary27_zero import wt
from flint import nmod_mat,ctx
from collections import defaultdict,Counter
from functools import lru_cache
ctx.threads=1
loc=(0,3,5,6);par=(1,2,4);lw=proj(wt,loc);pw=proj(wt,par)
# d is the parameter H4. u denotes W6.
orig=(z,a,b,c,d,e,u)
repl=(z,a,b,c,3*d-2*U[4],e,u)
assert U[4].compose(*repl)==d
def coeffs():
 args=tuple(v.compose(*repl)for v in args0)
 pp=D7*P23-D6*P24
 E=[(k,v.compose(*args))for k,v in F.items()]+[(29,pp.compose(*args))]
 for n,f in E:
  assert all(deg(m,wt)==n for m in f.monoms())
 return E
def combine(m,s):
 v=[0]*7
 for i,r in zip(loc,m):v[i]=r
 for i,r in zip(par,s):v[i]=r
 return tuple(v)
def plan(eq):
 top=[(k,{proj(m,loc):int(v)for m,v in p.to_dict().items()if deg(proj(m,loc),lw)==k})for k,p in eq]
 std=[];rules={};hist=[]
 for n in range(45):
  M=mons(lw,n);idx={m:i for i,m in enumerate(M)}
  rows=[];src=[]
  for j,(k,ts)in enumerate(top):
   for m in mons(lw,n-k):
    row=[0]*len(M)
    for t,v in ts.items():row[idx[mul(t,m)]]=v
    rows.append(row);src.append((j,m))
  if rows:
   T0=mat([r+[int(h==i)for i in range(len(rows))]for h,r in enumerate(rows)])
   red,rr=T0.rref();assert rr==len(rows)
   for row in red.tolist():
    piv=next((i for i,x in enumerate(row[:len(M)])if x),None)
    if piv is None:continue
    rules[M[piv]]=[(j,t,int(v))for (j,t),v in zip(src,row[len(M):])if v]
  keep=[m for m in M if m not in rules]
  std.extend(keep);hist.append(len(keep))
  if n>5 and not any(hist[-6:]):break
 else:raise AssertionError("relative quotient not finite")
 print('Hilbert',hist,'count',len(std),flush=True)
 return std,rules
def reduce_row(eq,pol,n,rules):
 # Current terms sorted by descending relative degree; only scalar leading systems used.
 mult=[nil]*len(eq)
 for k in range(n,8,-1):
  out=[defaultdict(int)for _ in eq]
  for m,v in pol.to_dict().items():
   h=proj(m,loc)
   if deg(h,lw)!=k or h not in rules:continue
   s=proj(m,par)
   for j,t,r in rules[h]:out[j][combine(t,s)]+=int(v)*r
  for j,mp in enumerate(out):
   if mp:
    x=T.from_dict({m:v%13 for m,v in mp.items()if v%13})
    pol-=x*eq[j][1];mult[j]+=x
 assert all(proj(m,loc)not in rules for m in pol.monoms())
 return pol,mult
def chain(eq,save):
 std,rules=plan(eq);assert len(std)==401
 keep=set(std)
 for m in keep:
  for j,t in enumerate(m):
   if t:assert tuple(x-(i==j)for i,x in enumerate(m))in keep
 starts=[m[1:]for m in std if not m[0]]
 assert len(starts)==23
 rows=[];N=0
 for m in starts:
  t=1+max(v[0]for v in std if v[1:]==m)
  n=deg((t,*m),lw);N+=t
  y=T.from_dict({combine((t,*m),(0,0,0)):1})
  rem,poly=reduce_row(eq,y,n,rules)
  assert y-rem==sum((v*f for v,(_,f)in zip(poly,eq)),nil)
  assert all(h[0]<t or proj(h,loc)[1:]!=m for h in rem.monoms())
  rows.append((m,t,n,y-rem,poly))
  print('z order',t,'weight',n,'terms',len(y-rem),sum(map(len,poly)),flush=True)
 assert N==401
 if save:
  with (here/'z401.cert').open('w',encoding='ascii')as f:
   for m,t,n,y,poly in rows:
    print(*m,t,n,file=f)
    for v in [y,*poly]:
     print(len(v),file=f)
     for ex,x in v.to_dict().items():print(*ex,int(x),file=f)
 return rows
def border(eq,save):
 global loc,par,lw,pw
 loc=(3,5,6);par=(0,1,2,4);lw=proj(wt,loc);pw=proj(wt,par)
 std,rules=plan(eq);assert len(std)==23
 keep=set(std)
 cut=sorted(set(tuple(x+(i==j)for i,x in enumerate(m))for j in range(3)for m in keep)-keep)
 assert len(cut)==29
 rows=[]
 for m in cut:
  n=deg(m,lw)
  y=T.from_dict({combine(m,(0,0,0,0)):1})
  rem,poly=reduce_row(eq,y,n,rules)
  assert y-rem==sum((v*f for v,(_,f)in zip(poly,eq)),nil)
  assert all(proj(h,loc)in keep for h in rem.monoms())
  rows.append((m,n,y-rem,poly))
 print('border',len(rows),'terms',sum(len(t[2])for t in rows),flush=True)
 if save:
  with (here/'border23.cert').open('w',encoding='ascii')as f:
   for m,n,y,poly in rows:
    print(*m,n,file=f)
    for v in [y,*poly]:
     print(len(v),file=f)
     for ex,x in v.to_dict().items():print(*ex,int(x),file=f)
 return rows
if __name__=='__main__':
 if sys.platform=='win32':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 eq=coeffs();print('raw',[(w,len(p))for w,p in eq])
 if '--border'in sys.argv:border(eq,'--save'in sys.argv)
 else:chain(eq,'--save'in sys.argv)

