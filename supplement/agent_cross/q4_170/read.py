"""Read exact q-polynomial projections independently of the C++ rank code."""
from pathlib import Path
import os,ctypes,struct,sys
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
from flint import nmod_mat,ctx
ctx.threads=1
import numpy as np
base=Path(__file__).resolve().parent
def get(f):return struct.unpack('<i',f.read(4))[0]
def vec(f):return np.frombuffer(f.read(get(f)*4),dtype='<i4')
def wt(x):return (0,3,6,9,12,15,18,6,12)[x%16]+(x//16)%128+4*((x//2048)%32)+5*(x//65536)
def read():
 with (base/'poly.bin').open('rb')as f:
  basis=vec(f);cols=vec(f)
  assert len(set(basis))==len(basis)==2342 and len(set(cols))==len(cols)==2046
  Y=np.array([wt(int(x))for x in basis])
  assert not np.any(Y[1:]<Y[:-1]) and np.max(Y)==75
  rows=[]
  for c in cols:
   d=get(f);assert get(f)==-1
   v=np.frombuffer(f.read(get(f)),dtype=np.uint8)
   parts=[]
   for n in range(d,-1,-2):
    j=int(np.searchsorted(Y,n,side='right'));l=(j+15)&~15
    assert np.all(v[:j]<13) and not np.any(v[j:l])
    parts.append(v[:j]);v=v[l:]
   assert len(v)==0
   rows.append((d,parts))
  assert not f.read()
  return rows,cols,basis,Y
def at(rows,cols,Y,p,q):
 A=np.zeros((len(rows),len(Y)),dtype=np.int32)
 for i,(d,r)in enumerate(rows):
  for j,v in enumerate(r):
   if p:
    assert p==1
    A[i,:len(v)]+=pow(q,j,13)*v.astype(np.int32)
   else:
    assert q==1
    A[i,:len(v)]+=(d-2*j==Y[:len(v)])*v
 B=(A[:,cols]%13).astype(np.uint8)
 M=nmod_mat(len(rows),len(rows),13)
 for i,x in enumerate(B.tolist()):
  for j,v in enumerate(x):M[i,j]=v
 return M
if __name__=='__main__':
 rows,cols,basis,Y=read()
 D=sum(d for d,r in rows);W=int(sum(Y[cols]));print('weights',D,W,(D-W)//2,flush=True)
 M=at(rows,cols,Y,1,6);print('det',M.det(),flush=True);assert M.det()==4
 if '--more' in sys.argv:
  for p,q in [(0,1)]+[(1,i)for i in range(13)if i!=6]:
   m=at(rows,cols,Y,p,q)
   print(p,q,'drop',len(rows)-m.rank(),flush=True)
