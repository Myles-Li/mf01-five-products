"""Portable data and exact count checks; does not reconstruct the residue lifts.
Use --rebuild to regenerate from the input, --ranks to redo 14 specializations.
"""
import os,sys,hashlib,subprocess,argparse
from pathlib import Path
for key in ("MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"):
 os.environ[key]="1"
import numpy as np
if not __debug__:raise RuntimeError("enable assertions")
bundle=Path("cert_hankel27")
W=np.array([1,1,3,5,6],dtype=np.int64)
degrees=[25975,30623,29237]
sizes=[6418,6786,6682]
drops=[[449,1,0,5,62,2,7,0,0,167,58,1,0],[505,0,0,25,61,2,10,3,2,240,69,2,0],[477,0,1,1,55,2,0,170,0,89,63,16,0]]
def create(k):
 from ordinary27_expand import fetch
 B,D=fetch(k)
 labels=np.array(list(D),dtype=np.uint8)
 assert list(D)==[tuple(x)for x in labels.tolist()]
 raw=np.frombuffer(b"".join(D.values()),dtype=np.uint8)
 piv=np.loadtxt(f"tmp/t27_{k}.1.12.piv",dtype=np.uint16)
 return dict(basis=np.array(B,dtype=np.uint8),keys=labels,coeff=raw,pivots=piv)
def name(k):return bundle/f"case{[180,176,170][k-1]}.npz"
def load(k):
 with np.load(name(k),allow_pickle=False) as data:
  B,keys,raw,piv=[data[v]for v in ("basis","keys","coeff","pivots")]
 assert B.shape==(14535,5) and keys.shape[1]==5 and int(raw.max())<13
 h=B@W
 a,b=B[h%2==0],B[h%2==1]
 d=keys@W-51
 assert np.all(d>=0)and not np.any(d%2)
 offsets=np.cumsum(np.r_[0,d//4+1])
 assert offsets[-1]==len(raw)
 return a,b,keys,raw,offsets,piv
def verify(k,rebuild=False,ranks=False):
 import ordinary27_hankel as h
 if rebuild:
  import verify_ordinary27_trace,ordinary27_ci45,ordinary27_expand
  verify_ordinary27_trace.verify(k)
  ordinary27_ci45.go(k)
  base=f"tmp/t27_{k}"
  result=subprocess.check_output(["tmp/ordinary27_dual.exe",base],stderr=subprocess.STDOUT,text=True)
  assert "t 143 terms 135000" in result
  Path(base+".dual.log").write_text(result,encoding="ascii")
  ordinary27_expand.fetch(k,True,True)
  h.look(k)
 if rebuild or ranks:
  assert h.assess(k,12)==sizes[k-1]
  assert h.assess(k,1,p=0)==[6129,6597,6563][k-1]
  inf=np.loadtxt(f"tmp/t27_{k}.0.1.piv",dtype=np.uint16)
  assert np.array_equal(inf,np.load(bundle/f"infty{k}.npy",allow_pickle=False))
 if ranks:
  for q in range(12):assert h.assess(k,q)==sizes[k-1]-drops[k-1][q]
 if rebuild:
  from audit_ordinary27_hankel import check_minor
  assert check_minor(k)==[5,4,7][k-1]
 xx=create(k)
 with np.load(name(k),allow_pickle=False) as L:
  assert all(np.array_equal(v,L[u])for u,v in xx.items())
 a,b,keys,raw,off,piv=load(k)
 i,j=piv.T
 assert len(i)==len(set(i))==len(set(j))==sizes[k-1]
 weight=int((a[i]@W).sum()+(b[j]@W).sum())-51*len(i)
 assert weight//4==degrees[k-1] and weight%4==2
 rinf=[6129,6597,6563][k-1]
 upper=(weight-2*(len(i)-rinf))//4
 assert upper==[25831,30529,29178][k-1]
 print("score",[180,176,170][k-1],"weight",weight,"degree bound",upper,"outside F13",upper-sum(drops[k-1]))
 print("SHA256",hashlib.sha256(name(k).read_bytes()).hexdigest())
if __name__=="__main__":
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--rebuild",action="store_true")
 parser.add_argument("--ranks",action="store_true")
 parser.add_argument("cases",nargs="*",type=int)
 args=parser.parse_args()
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in args.cases or (1,2,3):verify(k,args.rebuild,args.ranks)

