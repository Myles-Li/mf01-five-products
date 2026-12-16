from ordinary27_ci45 import *
from collections import Counter
from functools import lru_cache
import numpy as np
def shape(k):
 L=[tuple(map(int,s.split()[1:])) for s in Path(f"tmp/t27_{k}.txt").read_text().splitlines()if s.startswith("B ")]
 H=Counter()
 for x in L:H[x[1:]]=max(H[x[1:]],x[0]+1)
 assert sum(H.values())==len(L)==14535
 cells=Counter()
 for a,l in H.items():
  for b,m in H.items():cells[mul(a,b)]=max(cells[mul(a,b)],l+m-1)
 return L,cells
def plan(k,spec=None):
 B,_,rules=structure(k)
 L,cells=shape(k) if spec is None else spec
 mins={};need=Counter()
 def require(h,cap):
  if need[h]>=cap:return
  need[h]=cap
  if h in B:return
  v=next(v for v in rules if min(diff(h,v))>=0)
  mins[h]=v
  for x in rules[v]:
   g=mul(diff(h,v),x)
   assert (wd(g),tuple(-j for j in g))<(wd(h),tuple(-j for j in h))
   require(g,cap)
 for (a,*m),l in cells.items():
  require(tuple(m),a+l-1+wd(m))
 return B,rules,L,cells,need,mins
def order(B,need):
 T=B+sorted(set(need)-set(B),key=lambda m:(wd(m),tuple(-v for v in m)))
 return T
def writeplan(k,spec=None):
 B,rules,L,cells,need,mins=plan(k,spec)
 T=order(B,need); index={x:i for i,x in enumerate(T)}
 name=f'tmp/t27_{k}'
 with open(name+(".plan" if spec is None else ".rhsplan"),"w",encoding="ascii")as f:
  print(len(T),file=f)
  for m in T:
   h=wd(m)
   n=max((a+1 for a,*x in cells if tuple(x)==m),default=0)
   v=mins.get(m)
   c=sum(map(len,rules[v].values()))if v is not None else 0
   print(h,need[m],n,*[cells[(a,*m)]for a in range(n)],c,file=f)
   if v is None:continue
   for x,t in rules[v].items():
    j=index[mul(diff(m,v),x)]
    assert j<index[m]
    for (z,a,p,q),u in t.to_dict().items():print(j,z,a,2*p+4*q,q,int(u),file=f)
 return L,cells,need,T

def keys(cells,need,T,lo=51):
 for x in T:
  for t in range(lo,min(144,need[x])+1,2):
   for a in range(t-wd(x)+1):
    z=t-wd(x)-a
    if z<cells[(a,*x)]:yield (z,a,*x),1+(t-lo)//4
def basis(k):
 B=[tuple(map(int,s.split()[1:]))for s in Path(f"tmp/t27_{k}.txt").read_text().splitlines()if s.startswith("B ")]
 return B
def fetch(k,verify=False,build=False):
 import subprocess
 if build:
  L,cells,need,T=writeplan(k)
  print(k,subprocess.check_output(["tmp/ordinary27_moments.exe",f'tmp/t27_{k}'],text=True),end="",flush=True)
 else:
  B,rules,L,cells,need,mins=plan(k)
  T=order(B,need)
 raw=Path(f"tmp/t27_{k}.hankel").read_bytes()
 data={};pos=0
 for m,n in keys(cells,need,T):
  data[m]=raw[pos:pos+n];pos+=n
 assert pos==len(raw)and max(raw)<13
 assert (len(data),len(raw))==[(125896,958110),(125678,955641),(125795,957136)][k-1]
 if verify:
  from verify_ordinary27_trace import read,corr,enc
  polys,_,t=read(k)
  top=corr(t,polys[4],51)
  for x,y in data.items():
   if len(y)==1 and deg(x,(1,1,3,5,6))==51:assert top.get(enc(x),0)==y[0]
  print("degree 51 cross-check passed",flush=True)
 return L,data
if __name__=='__main__':
 for k in map(int,sys.argv[1:] or (1,2,3)):fetch(k,True,True)

