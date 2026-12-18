"""Check the archived moments, selected pivots and degree counts.
Native modes construct all necessary working files in a fresh directory.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from hankel27_inputs import BUNDLE, ROOT, SUFFIXES, SCORES, check_inputs

for key in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
 os.environ[key] = "1"
import numpy as np
if not __debug__:
 raise RuntimeError("enable assertions")
bundle = BUNDLE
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
def name(k):return bundle/f"case{SCORES[k-1]}.npz"
def load(k):
 with np.load(name(k),allow_pickle=False) as data:
  assert sorted(data.files)==["basis","coeff","keys","pivots"]
  B,keys,raw,piv=[data[v]for v in ("basis","keys","coeff","pivots")]
 assert B.dtype==keys.dtype==raw.dtype==np.uint8 and piv.dtype==np.dtype("<u2")
 assert piv.shape==(sizes[k-1],2) and keys.ndim==2 and raw.ndim==1
 assert B.shape==(14535,5) and keys.shape[1]==5 and int(raw.max())<13
 h=B@W
 a,b=B[h%2==0],B[h%2==1]
 assert (len(a),len(b))==(7269,7266)
 assert np.all(piv[:,0]<len(a)) and np.all(piv[:,1]<len(b))
 d=keys@W-51
 assert np.all(d>=0)and not np.any(d%2)
 offsets=np.cumsum(np.r_[0,d//4+1])
 assert offsets[-1]==len(raw)
 return a,b,keys,raw,offsets,piv
def compare_reference(k):
 # Compare the generated files themselves too, including every top moment.
 for ext in SUFFIXES:
  file=f"t27_{k}{ext}"
  got=Path("tmp")/file
  ref=bundle/"reference"/file
  if ext==".hankel":
   assert got.read_bytes()==ref.read_bytes(),file
  else:
   assert got.read_text("ascii").splitlines()==ref.read_text("ascii").splitlines(),file


def verify(k,rebuild=False,ranks=False):
 import ordinary27_hankel as h
 if not rebuild:
  for ext in SUFFIXES:
   file=f"t27_{k}{ext}"
   shutil.copyfile(bundle/"reference"/file,Path("tmp")/file)
  if ranks:
   h.look(k)
 else:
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
 inf=np.loadtxt(f"tmp/t27_{k}.0.1.piv",dtype=np.int64)
 archived=np.load(bundle/f"infty{k}.npy",allow_pickle=False)
 assert archived.dtype==np.dtype("<u2") and np.array_equal(inf,archived)
 assert inf.shape==([6129,6597,6563][k-1],2)
 for col,limit in zip(inf.T,(7269,7266),strict=True):
  assert col.min()>=0 and col.max()<limit and len(set(col))==len(col)
 if rebuild or ranks: compare_reference(k)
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
 print("SHA256",hashlib.sha256(name(k).read_bytes()).hexdigest(),flush=True)

def compile_native(rebuild):
 if os.name!="nt" or not shutil.which("cl.exe"):
  raise RuntimeError("Native modes require an x64 MSVC developer shell and AVX2. See REPRODUCE.md.")
 if any("NDEBUG" in os.environ.get(k,"") for k in ("CL","_CL_")):
  raise RuntimeError("enable C++ assertions")
 for tool in (["trace","dual","moments"] if rebuild else [])+["hankel"]:
  stem="ordinary27_"+tool
  subprocess.run(["cl.exe","/nologo","/O2","/EHsc","/std:c++17","/arch:AVX2",
                  "/UNDEBUG","/D_CRT_SECURE_NO_WARNINGS","/Fe:tmp/"+stem+".exe",
                  "/Fo:tmp/"+stem+".obj",ROOT/(stem+".cpp")],check=True)


def rebuild_rhs(k):
 import make_ordinary27_rhs as rhs
 import check_rhs_moments27
 import audit_rhs27
 subprocess.run(["tmp/ordinary27_dual.exe",rhs.base(k),"-142"],check=True)
 rebuilt=rhs.evidence(k)
 with np.load(rhs.name_rhs(k),allow_pickle=False) as old:
  assert sorted(old.files)==sorted(rebuilt)
  for key,value in rebuilt.items():
   assert np.array_equal(value,old[key]),(k,key)
 print("Matched regenerated RHS, including all 13 solutions for case",k,flush=True)
 check_rhs_moments27.rebuild(k)
 audit_rhs27.verify_all(k)


def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--rebuild",action="store_true",help="regenerate moments and the two selected pivot profiles")
 parser.add_argument("--ranks",action="store_true",help="recompute all 14 ranks per case")
 parser.add_argument("--rhs",action="store_true",help="also regenerate RHS solutions (requires --rebuild)")
 parser.add_argument("cases",nargs="*",type=int,metavar="CASE")
 args=parser.parse_args()
 cases=args.cases or [1,2,3]
 if len(set(cases))!=len(cases) or not set(cases)<={1,2,3}:
  parser.error("use each of 1, 2, 3 at most once")
 if args.rhs and not args.rebuild:
  parser.error("--rhs needs --rebuild")
 check_inputs(cases)
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x4000)
 from flint import ctx
 ctx.threads=1
 print("Moment input:", "regenerated from equations" if args.rebuild else "archived tables")
 print("Rank calculations per case:",14 if args.ranks else 2 if args.rebuild else 0)
 print("RHS regeneration:",args.rhs,flush=True)
 # Original builders address tmp/ relative to the process directory.
 # Never read, overwrite or require a previous research workspace.
 original=Path.cwd()
 with tempfile.TemporaryDirectory(prefix="mf01-hankel-") as folder:
  try:
   os.chdir(folder)
   Path("tmp").mkdir()
   if args.rebuild or args.ranks:
    compile_native(args.rebuild)
   for k in cases:
    verify(k,args.rebuild,args.ranks)
    if args.rhs:
     rebuild_rhs(k)
  finally:
   os.chdir(original)
 print("Hankel checks passed for",len(cases),"case(s).")


if __name__=="__main__":
 main()
