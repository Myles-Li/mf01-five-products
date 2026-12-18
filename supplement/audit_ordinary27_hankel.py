"""Check the selected square minors independently of ordinary27_hankel.cpp.
No packed C++ table or panel-elimination code used. One matrix at a time.
"""
import os,sys
for name in ('MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
 os.environ[name]='1'
import numpy as np
from pathlib import Path
from flint import nmod_mat, ctx
from ordinary27_expand import fetch
from time import perf_counter
def chart(k,q=12,load_values=True):
 B,tab=fetch(k)
 w=np.array((1,1,3,5,6))
 piv=Path(f"tmp/t27_{k}.1.{q}.piv")
 rows,cols=np.loadtxt(piv,dtype=int,unpack=True)
 assert len(set(rows))==len(set(cols))==len(rows)
 X=np.array(B)
 i=(X@w)%2
 Y=X[i==0][rows];Z=X[i==1][cols]
 d=int((Y.sum(0)+Z.sum(0))@w-51*len(rows))
 assert d%2==0 and d>=0
 if not load_values:return len(rows),d//4
 # Different order of digits from the C++ lookup. Sum codes without carries.
 pitch=np.array([1,256,256*128,256*128*16,256*128*16*16])
 assert np.all(2*X.max(axis=0)<[256,128,16,16,8])
 assert np.all(np.max(np.array(list(tab)),axis=0)<[256,128,16,16,8])
 values=np.zeros(256*128*16*16*8,np.uint8)
 # Horner in reverse coefficient order
 for m,c in tab.items():
  r=0
  for t in c[::-1]:r=(r*q+t)%13
  values[int(pitch@m)]=r
 rr,cc=Y@pitch,Z@pitch
 a=np.empty((len(rr),len(cc)),np.uint8)
 for i in range(0,len(rr),128):a[i:i+128]=values[rr[i:i+128,None]+cc[None,:]]
 return a,d//4

def mm(A,B):
 # Block length <= 192, all terms and partial sums <= 192*12^2 < 2^24.
 # A standard binary32 dot product is exact here. Check before reducing.
 X=A.astype(np.float32)@B.astype(np.float32)
 assert X.min()>=0 and X.max()<=192*12**2
 R=X.astype(np.int32)
 assert np.array_equal(X,R)
 return (R%13).astype(np.uint8)
def check_minor(k,q=12,block=176):
 a,deg=chart(k,q)
 n=len(a)
 assert block<=192
 if q==12:assert (n,deg)==[(6418,25975),(6786,30623),(6682,29237)][k-1]
 det=1
 for j in range(0,n,block):
  l=min(j+block,n)
  B=nmod_mat(a[j:l,j:l].tolist(),13)
  det=(det*int(B.det()))%13
  assert det
  if l==n:break
  inv=np.array(B.inv().tolist(),np.uint8)
  top=mm(inv,a[j:l,l:])
  for r in range(l,n,512):
   rest=a[r:r+512,l:]
   rest[:]=(rest+13-mm(a[r:r+512,j:l],top))%13
 print("k,q,order,degree bound,det",k,q,n,deg,det,flush=True)
 return det
if __name__=="__main__":
 from contextlib import chdir
 from tempfile import TemporaryDirectory
 from shutil import copyfile
 from hankel27_inputs import BUNDLE, SUFFIXES, check_inputs
 if not __debug__: raise RuntimeError("enable assertions")
 ctx.threads=1
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or (1,2,3)):
  check_inputs([k])
  with TemporaryDirectory(prefix="mf01-minor-") as scratch, chdir(scratch):
   Path("tmp").mkdir()
   for ext in SUFFIXES:
    file=f"t27_{k}{ext}"
    copyfile(BUNDLE/"reference"/file,Path("tmp")/file)
   s=perf_counter()
   assert check_minor(k)==[5,4,7][k-1]
   print(perf_counter()-s,flush=True)
