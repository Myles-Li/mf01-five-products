"""Specialize the compressed bivariate pairing, with exact GF(13) arithmetic."""
from ordinary27_expand import fetch
import numpy as np
from pathlib import Path
import os,ctypes,sys,subprocess
if not __debug__:raise RuntimeError("enable assertions")
def look(k):
 B,data=fetch(k)
 radix=2*np.max(np.array(B,dtype=np.int64),axis=0)+1
 pitch=np.cumprod(np.concatenate(([1],radix[:-1])))
 weights=np.array([1,1,3,5,6])
 R=np.array(B,dtype=np.int64)
 w=R@weights
 a=R[(w%2)==0];b=R[(w%2)==1]
 assert len(a)==7269 and len(b)==7266
 m=np.array(list(data))
 assert np.all(m<radix)
 count=int(np.prod(radix))
 assert count<30000000
 with open(f"tmp/t27_{k}.lookup","wb")as f:
  np.concatenate(([len(a),len(b),len(m),count],a@pitch,b@pitch,a@weights,b@weights,m@pitch,m@weights)).astype("<i4").tofile(f)
 print(k,"lookup codes",count,flush=True)
def assess(k,q,p=1):
 base=f"tmp/t27_{k}";out=base+f".{p}.{q}.piv"
 exe="tmp/ordinary27_hankel.exe"
 x=subprocess.check_output([exe,base,str(p),str(q),out],text=True)
 print(k,x,flush=True)
 return int(x.split()[5])
if __name__=="__main__":
 if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or [1,2,3]):
  look(k)
  assert assess(k,12)==(6418,6786,6682)[k-1]

