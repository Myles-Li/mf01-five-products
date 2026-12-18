"""Self-contained check of both specializations in cert_hankel27.
Needs only Python with numpy and python-flint, no C++ binaries or scratch files.
For each matrix eliminate the specified nonsingular block and check that the
remaining rectangular Schur complement is identically zero in F_13.
"""
from verify_ordinary27_hankel import *
from flint import nmod_mat,ctx
ctx.threads=1
from time import perf_counter

def mm(A,B):
 # Every sum, in any order, is in [0,192*144] and binary32-exact.
 assert A.shape[1]==B.shape[0]<=192
 v=A.astype(np.float32)@B.astype(np.float32)
 z=v.astype(np.int32)
 assert np.array_equal(v,z) and z.min()>=0 and z.max()<=192*144
 return (z%13).astype(np.uint8)

def permute(order,n):
 assert len(set(order))==len(order) and int(order.max())<n
 return np.r_[order,np.setdiff1d(np.arange(n),order)]

def matrix(k,infty):
 check_inputs([k])
 a,b,keys,raw,off,piv=load(k)
 assert (len(a),len(b))==(7269,7266)
 if infty:
  piv=np.load(bundle/f"infty{k}.npy",allow_pickle=False)
  assert piv.shape==([6129,6597,6563][k-1],2)
 else:
  assert piv.shape==(sizes[k-1],2)
 rows,cols=piv.T
 weight=int((a[rows]@W).sum()+(b[cols]@W).sum())-51*len(rows)
 if not infty:assert weight==[103902,122494,116950][k-1]
 radix=a.max(0).astype(np.int64)+b.max(0)+1
 assert np.all(keys<radix)
 stride=np.cumprod(np.r_[1,radix[::-1][:-1]])[::-1]
 addr=keys@stride
 assert len(set(addr))==len(keys)
 # 255 marks a missing key. All pairs of weight below 51 are zero.
 t=np.full(int(radix.prod()),255,np.uint8)
 if infty:
  t[addr]=np.where((keys@W-51)%4==0,raw[off[1:]-1],0)
 else:
  signs=np.where((np.arange(len(raw))-np.repeat(off[:-1],np.diff(off)))%2,-1,1)
  t[addr]=np.add.reduceat(raw*signs,off[:-1])%13
 x=a[permute(rows,len(a))];y=b[permute(cols,len(b))]
 i,j=x@stride,y@stride
 h,g=x@W,y@W
 M=np.empty((len(i),len(j)),np.uint8)
 for l in range(0,len(i),128):
  r=slice(l,l+128)
  M[r]=np.where(h[r,None]+g[None,:]<51,0,t[i[r,None]+j[None,:]])
 assert M.max()<13
 return M,len(piv),weight

def audit(k,infty,block=176):
 start=perf_counter()
 A,n,weight=matrix(k,infty)
 det=1
 for i in range(0,n,block):
  j=min(i+block,n)
  X=nmod_mat(A[i:j,i:j].tolist(),13)
  det=det*int(X.det())%13
  assert det
  T=mm(np.asarray(X.inv().tolist(),np.uint8),A[i:j,j:])
  for l in range(j,len(A),384):
   D=A[l:l+384,j:]
   D[:]=(D+13-mm(A[l:l+384,i:j],T))%13
 assert not A[n:,n:].any()
 if not infty:assert det==[5,4,7][k-1]
 print(k,"infty" if infty else "q=12","rank",n,"minor",det,"seconds",round(perf_counter()-start,2),flush=True)
 return n,weight

if __name__=="__main__":
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or (1,2,3)):
  R,w=audit(k,False)
  r,_=audit(k,True)
  limit=(w-2*(R-r))//4
  assert limit==[25831,30529,29178][k-1]
  print("degree bound",limit,flush=True)
