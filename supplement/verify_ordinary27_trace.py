"""Verify the top functional and its compressed multiplication pairing.
The C++ builder emits standard monomials and one scalar per top monomial.
No C++ reduction is trusted by the pairing checks below.
"""
from verify_ordinary27_free import top,write13,hilbert,Path
import numpy as np
import subprocess,sys
from flint import nmod_mat
from functools import lru_cache
from collections import Counter
if not __debug__:raise RuntimeError("enable assertions")
w=(1,1,3,5,6)
# The exponents satisfy z,a<=144, c<=48, e<=28, g<=24 in the pairings.
# Shifts of a weight-72 moment by a top row are looked up at exactly 72.
code=(1<<32,1<<24,1<<16,1<<8,1)
def enc(x):return sum(i*j for i,j in zip(x,code))
def deg(x):return sum(i*j for i,j in zip(x,w))
@lru_cache(None)
def mons(W,d):
 if not W:return ((),)if d==0 else ()
 return tuple((j,)+x for j in range(1+d//W[0])for x in mons(W[1:],d-j*W[0]))
def mon(d):return np.array([enc(x)for x in mons(w,d)],dtype=np.int64)

def read(k):
 h=top(k,None,False)
 name=f"tmp/t27_{k}.txt"
 path=f"tmp/t27_{k}.base"
 write13(path,h[:4]+h[5:],w)
 log=subprocess.check_output(["tmp/ordinary27_trace.exe",path,name],text=True)
 B=[];t={}
 for line in Path(name).read_text().splitlines():
  row=line.split()
  x=tuple(map(int,row[1:6]))
  if row[0]=="B":B.append(x)
  else:
   assert row[0]=="T" and deg(x)==72 and 0<int(row[6])<13
   assert enc(x) not in t
   t[enc(x)]=int(row[6])
 assert len(B)==len(set(B))==14535
 assert sorted(map(deg,B))==[i for i,m in enumerate(hilbert([9,17,18,19,25])) for _ in range(m)]
 return h,B,t
def nonzero(data):
 return {enc(m):int(c)for m,c in data.to_dict().items()}
def at(T,points):
 flat=points.reshape(-1)
 return np.fromiter((T.get(x,0)for x in flat),dtype=np.int64,count=len(flat)).reshape(points.shape)
def corr(t,f,n):
 m=mon(n)
 r=np.zeros(len(m),dtype=np.int64)
 # For each input shift u, sum all f[v] * t[u+v].
 # Sorted lookup vectorized over the possible u.
 keys=np.array(sorted(t)+[1<<55],dtype=np.int64)
 vals=np.array([t.get(k,0)for k in keys],dtype=np.int64)
 for v,c in nonzero(f).items():
  z=m+v
  pos=np.searchsorted(keys,z)
  r+=np.where(keys[pos]==z,vals[pos]*c,0)
 return {int(i):int(c%13)for i,c in zip(m,r)if c%13}
def support(B):
 heights=Counter()
 for m in B:heights[m[1:]]=max(heights[m[1:]],m[0]+1)
 assert sum(heights.values())==len(B)
 lengths={}
 for x,s in heights.items():
  for y,t in heights.items():
   xy=tuple(a+b for a,b in zip(x,y))
   lengths[xy]=max(s+t-1,lengths.get(xy,0))
 dh=Counter(deg((j,*x)) for x,l in lengths.items()for j in range(l))
 return len(heights),len(lengths),sum(dh.values()),sum(dh[i]for i in range(51,144,2)),sum(dh[i]*(1+(i-51)//4)for i in range(51,144,2))
def verify(k):
 h,B,t=read(k)
 for f,d in zip(h,[9,17,18,19,21,25]):
  if d!=21:assert not corr(t,f,72-d)
 m=corr(t,h[4],51)
 blocks=[np.array([enc(x)for x in B if deg(x)==i],dtype=np.int64)for i in range(73)]
 def rank_table(v,d):
  ranks=[]
  for i in range(d//2+1):
   x=blocks[i];y=blocks[d-i]
   sub=at(v,x[:,None]+y[None,:])
   a=nmod_mat(sub.tolist(),13)
   assert a.rank()==min(len(x),len(y))
   ranks.append(a.rank())
  return 2*sum(ranks)-(ranks[-1]if d%2==0 else 0)
 assert rank_table(t,72)==14535
 assert rank_table(m,51)==5530
 print("k",k,"nonzero",len(t),len(m),"paired ranks 14535 5530",flush=True)
 stats=support(B)
 print("support",stats,flush=True)
 return stats
if __name__=="__main__":
 for k in (1,2,3):verify(k)

