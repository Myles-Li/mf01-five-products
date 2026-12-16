"""Internal complete intersection for residue propagation. Variable order (z,a,b,c,d,e,g).
Use p=b, q=d-2z^4. Every leading-row pivot is over F13; no base inverses.
"""
from verify_ordinary27_zero import data_gen,nmod_mpoly_ctx
from ordinary27_actions import mons,mul,deg,mat
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from time import perf_counter
import sys
if not __debug__:raise RuntimeError("enable assertions")
W=(3,5,6);baseW=(1,1,2,4)
R=nmod_mpoly_ctx.get(tuple("zapq"),13)
Z,A,P,Q=R.gens()
O=0*Z;one=Z**0
def dec(X):
 g=defaultdict(dict)
 for m,t in X.to_dict().items():
  i,j,p,c,q,e,u=m
  g[c,e,u][i,j,p,q]=int(t)
 return {m:R.from_dict(d)for m,d in g.items()}
def add(v,m,f):
 if f:
  v[m]=v.get(m,O)+f
  if not v[m]:del v[m]
def diff(a,b):return tuple(i-j for i,j in zip(a,b,strict=True))
def wd(m):return deg(m,W)
def shift(x,u):return {mul(m,u):a for m,a in x.items()}
def toprows(fs,w):
 h=mons(W,w)
 B={x:i for i,x in enumerate(h)}
 rows=[];labels=[]
 for d in (9,18,25):
  for u in mons(W,w-d):
   rr=[0]*len(h)
   for m,f in fs[d].items():
    if wd(m)!=d:continue
    rr[B[mul(m,u)]]=int(f(0,0,0,0))
   rows.append(rr);labels.append((d,u))
 if not rows:return []
 r,n=mat([a+[int(i==j)for j in range(len(rows))]for i,a in enumerate(rows)]).rref()
 L=[]
 for vec in r.tolist():
  j=next((j for j,a in enumerate(vec[:len(h)])if a),None)
  if j is not None:L.append((h[j],[(d,u,int(t))for (d,u),t in zip(labels,vec[len(h):],strict=True)if t]))
 return L
def normal(v,rules):
 v=dict(v);out={}
 while v:
  m=max(v,key=wd);f=v.pop(m)
  for t,r in rules.items():
   if all(i>=j for i,j in zip(m,t)):
    s=diff(m,t)
    for j,h in r.items():add(v,mul(s,j),h*f)
    break
  else:add(out,m,f)
 return out
@lru_cache(maxsize=1)
def structure(k):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 F={n:f.compose(z,a,b,c,d+2*z**4,e,g)for n,f in F.items()}
 fs={n:dec(v)for n,v in F.items()}
 rules={};std=[]
 for w in range(45):
  piv=toprows(fs,w);unavail=set()
  for m,terms in piv:
   unavail.add(m)
   if any(all(i>=j for i,j in zip(m,t))for t in rules):continue
   v={}
   for d0,u,l in terms:
    for t,p0 in fs[d0].items():add(v,mul(t,u),p0*(-l))
   assert v.pop(m)==-one
   assert all(wd(t)<=w for t in v)
   r=normal(v,rules)
   assert all(t in std or wd(t)==w for t in r)
   rules[m]=r
  std.extend(m for m in mons(W,w)if m not in unavail)
 assert len(std)==45 and wd(std[-1])==38
 assert set(rules)=={(1,0,1),(0,0,3),(2,3,0),(0,5,0),(7,2,0),(12,0,0)}
 for d in (9,18,25):assert not normal(fs[d],rules)
 for r in rules.values():assert set(r)<=set(std)
 return std,fs,rules
def matrix(k,d):
 B,F,rules=structure(k)
 U=normal(F[d],rules)
 J={};r=[]
 for m in B:
  if not any(m):v=U
  else:
   j=next(i for i,n in enumerate(m)if n)
   h=tuple(int(i==j)for i in range(3))
   v=normal(shift(J[diff(m,h)],h),rules)
  J[m]=v
  r.append([v.get(t,O)for t in B])
 return r
def dump(k,d,M):
 B,_,_=structure(k)
 path=Path(f"tmp/t27_{k}_{d}.tbl")
 count=0
 with path.open('w',encoding="ascii") as f:
  print(len(B),d,file=f)
  for m in B:print(*m,file=f)
  for i,row in enumerate(M):
   for j,h in enumerate(row):
    if not h:continue
    t=h.to_dict()
    print(i,j,len(t),file=f)
    for m,c in t.items():
     assert deg(m,baseW)+wd(B[j])==wd(B[i])+d
     print(*m,int(c),file=f)
     count+=1
 return count
def go(k):
 start=perf_counter()
 B,F,rules=structure(k)
 print(k,"rules",[(m,sum(map(len,r.values())))for m,r in rules.items()],perf_counter()-start,flush=True)
 for d in (17,19,21):
  M=matrix(k,d)
  print(k,d,"matrix",sum(len(h)for row in M for h in row),perf_counter()-start,flush=True)
  print("written",dump(k,d,M),perf_counter()-start,flush=True)
if __name__=="__main__":
 for k in map(int,sys.argv[1:]or [1,2,3]):go(k)

