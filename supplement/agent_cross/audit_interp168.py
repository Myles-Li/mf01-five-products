"""Independent exact F13 interpolation checks; read only 20 rows of each sample."""
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
from bisect import bisect_right
from math import comb
import numpy as np
if not __debug__:raise RuntimeError()
root=Path(__file__).resolve().parents[1]/'tmp'/'nonpar'
W=[3,4,5,6,7,13]
def degree(key):
 total=0
 for w in reversed(W):
  key,k=divmod(key,128)
  total+=k*w
 assert key==0
 return total
def plan(name):
 with open(root/name)as f:
  D,m,n,k=map(int,f.readline().split())
  rows=[list(map(int,f.readline().split()))for _ in range(n)]
  tops=[tuple(map(int,f.readline().split()))for _ in range(k)]
  labels=list(map(int,f.readline().split()))
  assert not f.read().strip()
 assert len(labels)==m and len(set(labels))==m
 ids=[]
 for d,t,u,p in rows:
  if t>=200:u=ids[u]
  ids.append((d,t,u))
 assert len(set(ids))==n
 return D,m,n,rows,tops,labels,ids
def pair_values(q):
 # Expand by the binomial theorem, independently of the program's
 # two-channel iteration. Here a+c*sqrt(2) is numbered a+13c.
 c,a=divmod(q,13)
 v=[[],[]]
 for k in range(84):
  for side in (0,1):
   v[side].append(sum(comb(k,j)*a**(k-j)*c**j*2**(j//2)
                     for j in range(side,k+1,2))%13)
 return v
def main():
 D,m,n,rows,tops,labels,ids=plan('plan2.txt')
 assert (D,m,n,len(tops))==(166,3026,1995,134)
 with open(root/'scalar.meta')as f:
  head=list(map(int,f.readline().split()))
  pc,cw,rw=[list(map(int,f.readline().split()))for _ in range(3)]
  assert not f.read().strip()
 assert head==[n,m,7,2,D] and pc==[r[3]for r in rows]and all(0<=i<m for i in pc)and len(set(pc))==n
 assert cw==list(map(degree,labels))==sorted(cw)
 assert rw[:n]==sorted(r[0]for r in rows)==[r[0]for r in rows]
 assert rw[n:]==[104]+[104+x for x in W]
 assert max(rw)==166
 assert (sum(rw[:n])-sum(cw[p]for p in pc))//2==56236
 print('metadata, pivots, weights and labels passed',len(pc),len(cw),rw[n:])
 # Verify the width formula by an independent count per column.
 offsets=[0];width=[]
 for i,r in enumerate(rw):
  a=[bisect_right(cw,r-2*k)for k in range(84)]
  assert sum(a)==sum(max(0,1+(r-w)//2)for w in cw)
  offsets.append(offsets[-1]+sum(a));width.append(a)
 assert offsets[-1]==(root/'scalar.bin').stat().st_size==221163452
 print('byte offsets',offsets[0],offsets[n],offsets[-1])
 qs=list(range(13,55))+[2,67]
 assert [int(line.split()[0])for line in (root/'samples.log').read_text().splitlines()]==qs
 orbits=[(q%13,q//13)for q in qs[:42]]
 both=set(orbits+[(a,-c%13)for a,c in orbits]);assert len(both)==84
 assert all((q%13,q//13)not in both for q in qs[42:])
 A=np.asarray([row for q in qs for row in pair_values(q)],dtype=np.int32)
 f=np.fromfile(root/'weights.bin',dtype=np.uint8)
 assert len(f)==88*84 and max(f)<13
 V=f.reshape((88,84)).astype(np.int32)
 assert np.array_equal(V[:84]@A[:84]%13,np.eye(84,dtype=np.int32))
 assert np.array_equal(A[:84]@V[:84]%13,np.eye(84,dtype=np.int32))
 assert np.array_equal(V[84:]@A[:84]%13,A[84:])
 for x in range(84*144+1):
  p=x-13*((5041*x)>>16)
  assert min(p,(p-13)&65535)==x%13
 print('both inverse identities, extra evaluations and full reduction range passed')
 # Fixed plan samples outside interpolation set from earlier work.
 D1,m1,n1,_,tops1,labels1,ids1=plan('rplan.txt')
 assert (D1,m1,tops1,labels1)==(D,m,tops,labels)
 prev={x:i for i,x in enumerate(ids1)}
 trials=[(q,root/'pairs'/f'pair{q}.dat',False)for q in qs]
 for q in (1,3,5):trials.append((q,root/f'ev{q}.bin',q!=5))
 for _,p,legacy in trials:assert p.stat().st_size==2*m*((n1 if legacy else n)+7)
 B=np.asarray([row for q,_,_ in trials for row in pair_values(q)],dtype=np.int32)
 test=[0,1,5,15,16,253,499,777,1000,1324,1703,1984,n-1]+list(range(n,n+7))
 assert len(set(test))==20
 checked=0
 with open(root/'scalar.bin','rb')as f:
  for i in test:
   f.seek(offsets[i]);Z=np.zeros((84,m),dtype=np.int32)
   for j,w in enumerate(width[i]):Z[j,:w]=np.frombuffer(f.read(w),dtype=np.uint8)
   assert np.max(Z)<13 and f.tell()==offsets[i+1]
   expected=B@Z%13
   for k,(q,p,legacy)in enumerate(trials):
    j=i if not legacy else prev.get(ids[i])if i<n else i-n+n1
    if j is None:continue
    with open(p,'rb')as bb:
     bb.seek(2*m*j)
     raw=np.frombuffer(bb.read(2*m),dtype=np.uint8).reshape(m,2)
    assert np.array_equal(raw.T,expected[2*k:2*k+2]),(i,j,q)
    checked+=m
 print('20 rows including all goals',test)
 print('verified extension-field entries',checked,'including prior rows at b=1,3,5 when present')
if __name__=='__main__':main()
