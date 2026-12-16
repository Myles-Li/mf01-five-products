"""Probe the support of the ordinary chart by right hand sides over F_13."""
from verify_ordinary27_hankel import *
import ordinary27_expand as e
from collections import Counter
from flint import nmod_mat
from itertools import combinations_with_replacement
from time import perf_counter
def shifts(n=3):
 # Z=z^2, A=za, C=zc, E=ze, G=g
 terms=[(0,)*5]
 for r in range(1,n+1):
  for t in combinations_with_replacement(range(5),r):
   terms.append(tuple(t.count(j)for j in range(5)))
 for t in list(terms):
  s=(t[0]+7,*t[1:])
  if s not in terms:terms.append(s)
 for i in range(17):
  if (i,0,0,0,0) not in terms:terms.append((i,0,0,0,0))
 return terms
def exps(terms):
 return np.array([(16+2*x+a+c+y,a,c,2+y,2+g)for x,a,c,y,g in terms],np.int64)
def base(k):return f"tmp/t27_{k}"
def setup(k,terms,build=True):
 b=base(k)
 A=load(k)[0].astype(np.int64)
 X=exps(terms)
 assert max(X@W)<=70
 limit=np.maximum(A.max(0)+X.max(0),[143,0,0,0,0])+1
 cells=Counter()
 vectors=X.tolist()
 for z,a,c,y,g in A.tolist():
  for u,v,w,x,t in vectors:
   r=(a+v,c+w,y+x,g+t)
   cells[r]=max(cells[r],1+z+u)
 if build:
  _,_,need,T=e.writeplan(k,(A,cells))
  print(k,"triples",len(T),flush=True)
  out=subprocess.check_output(["tmp/ordinary27_moments.exe",b,"rhs"],text=True)
  print(k,out,end="",flush=True)
 else:
  B,_,_,_,need,_=e.plan(k,(A,cells))
  T=e.order(B,need)
 keys=[];length=[]
 for m,n in e.keys(cells,need,T,lo=72):
  keys.append(m);length.append(n)
 keys=np.array(keys,dtype=np.int64)
 off=np.cumsum(np.r_[0,length])
 raw=np.fromfile(b+".rhsval",np.uint8)
 assert len(raw)==off[-1] and raw.max()<13
 stride=np.cumprod(np.r_[1,limit[:-1]])
 assert np.all(keys<limit) and np.prod(limit)<300000000
 ix=np.argsort(keys@stride)
 addr=(keys@stride)[ix]
 assert min(np.diff(addr))>0
 codes=(A@stride)[:,None]+(X@stride)[None,:]
 codes[(A@W)[:,None]+(X@W)[None,:]<72]=-1
 positions=np.searchsorted(np.r_[-1,addr],codes)
 assert np.array_equal(np.r_[-1,addr][positions],codes)
 ptr=np.r_[len(keys),ix][positions]
 coeff=np.zeros((len(length)+1,max(length)),np.int64)
 for i in range(coeff.shape[1]):
  valid=np.where(np.array(length)>i)[0]
  coeff[valid,i]=raw[off[valid]+i]
 return ptr,coeff
def reduce(k,q,ptr,coeff):
 b=base(k)
 powers=np.array([pow(int(q),i,13)for i in range(coeff.shape[1])])
 A=(coeff@powers%13)[ptr].astype(np.uint8)
 path=b+f".rhs_{q}"
 with open(path,"wb")as f:
  np.array([A.shape[1]],dtype="<i4").tofile(f)
  A.tofile(f)
 out=subprocess.check_output(["tmp/ordinary27_hankel.exe",b,"1",str(q),path+".piv",path],text=True)
 rank=int(out.split()[5])
 assert rank==sizes[k-1]-drops[k-1][q]
 assert Path(path+".piv").read_bytes()==Path(b+f".1.{q}.piv").read_bytes()
 return np.fromfile(path+".red",np.uint8).reshape(7269-rank,A.shape[1])
def basis(A):
 mat=nmod_mat(A.tolist(),13)
 R,r=mat.rref()
 return np.array(R.tolist()[:r],np.int64).reshape(r,A.shape[1])
def work(k,qs=None,build=True):
 start=perf_counter()
 terms=shifts()
 ptr,coeff=setup(k,terms,build)
 print(k,"columns",len(terms),"prepared",round(perf_counter()-start,2),flush=True)
 for q in (qs if qs is not None else np.nonzero(drops[k-1])[0].tolist()):
  A=reduce(k,q,ptr,coeff)
  U=basis(A)
  print(k,q,"drop",drops[k-1][q],"rank",len(U),"first 6",U[:5,:6].tolist(),"time",round(perf_counter()-start,2),flush=True)
  np.save(base(k)+f".rhs_{q}.npy",U,allow_pickle=False)
if __name__=="__main__":
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:] or (1,2,3)):work(k)

