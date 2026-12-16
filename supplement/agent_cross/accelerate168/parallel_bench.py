"""Convert the 771x855 parallel benchmark to nonparallel discovery format."""
from pathlib import Path
import os,ctypes,struct
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
import numpy as np
if not __debug__:raise RuntimeError()
base=Path(__file__).resolve().parent
src=base.parent.parent/'agent_five'/'parunit'
weights=[3,4,5,6,7,13]
def weight(k):return sum(w*((k>>(7*(5-i)))&127)for i,w in enumerate(weights))
def read(f,s='i'):return struct.unpack('<'+s,f.read(struct.calcsize('<'+s)))[0]
A=np.zeros((778,40,855),dtype=np.uint8)
off,wt,eq,key,piv,*coeff=map(int,(src/'gain.txt').read_text().split());assert len(coeff)==770
for first,last in [(0,300),(300,855)]:
 with (src/f'mat{first}.bin').open('rb')as f:
  assert [read(f)for _ in range(6)]==[78,2,855,770,first,last]
  cols=[read(f)for _ in range(770)]+[piv]
  pos=f.tell()
  w=[]
  for _ in range(770):
   w.append(read(f));f.seek(read(f),1)
  width=[max(0,min(read(f),last)-first)for _ in range(79)]
  cw=[weight(read(f,'Q'))for _ in range(855)]
  assert read(f)==2
  goalpos=f.tell()
  def load(fid,i,d):
   assert read(fid)==d;sz=read(fid)
   for l in range(d//2+1):
    m=width[d-2*l];n=(m+15)//16*16
    A[i,l,first:first+m]=np.frombuffer(fid.read(n),dtype=np.uint8,count=m)
    sz-=n
   assert not sz
  f.seek(pos)
  for i,d in enumerate(w):load(f,i,d)
  f.seek(goalpos)
  targets=[38]+[38+q for q in weights]
  for i,d in enumerate(targets):load(f,771+i,d)
  assert not f.read()
 with (src/f'extra{first}.bin').open('rb')as f:
  while (read(f),read(f,'Q'))!=(eq,key):
   read(f);f.seek(read(f),1)
  load(f,770,wt)
assert np.max(A)<13
# Use exact synthetic division by b-2 on the unshifted input.
for l in range(40):
 row=A[770,l].astype(np.int32)
 for i,c in enumerate(coeff):row-=c*A[i,l].astype(np.int32)
 A[770,l]=row%13
for l in range(39,0,-1):A[770,l-1]=(A[770,l-1]+2*A[770,l])%13
assert not np.any(A[770,0])
A[770,:39]=A[770,1:]
A[770,39]=0
wr=w+[78]+targets
assert sorted(cw)==cw and sorted(wr[:771])==wr[:771]
with (base/'parallel.meta').open('w')as g:
 print(771,855,7,2,78,file=g)
 for ar in (cols,cw,wr):print(*ar,file=g)
with (base/'parallel.bin').open('wb')as g:
 for i,d in enumerate(wr):
  for j in range(d//2+1):
   import bisect
   v=bisect.bisect_right(cw,d-2*j)
   assert not np.any(A[i,j,v:])
   g.write(A[i,j,:v].tobytes())
print('parallel test input saved',771,855)
