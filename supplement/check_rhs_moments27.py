"""Rebuild only the seven required columns. Enforce top layer directly."""
from ordinary27_rhs import *
def rebuild(k):
 name=base(k)
 zero=(7,0,0,0,0)
 terms=[zero]+[tuple(t+int(i==j)for i,t in enumerate(zero)) for j in range(5)]+[(9,0,0,0,0)]
 shifts=exps(terms)
 assert shifts.tolist()==[[30,0,0,2,2],[32,0,0,2,2],[31,1,0,2,2],[31,0,1,2,2],[31,0,0,3,2],[30,0,0,2,3],[34,0,0,2,2]]
 ptr,coeff=setup(k,terms,True)
 V=coeff[ptr]
 with np.load(bundle/f"rhs{k}.npz",allow_pickle=False)as d:
  assert V.shape==(7269,7,15)and np.array_equal(V,d["V"])
 top={}
 for line in Path(name+".txt").read_text().splitlines():
  if line.startswith("T "):
   u=[int(t)for t in line.split()[1:]]
   top[tuple(u[:5])]=u[5]
 a=load(k)[0]
 i,j=np.nonzero((a@W)[:,None]+(shifts@W)[None,:]==72)
 assert len(i)>0
 for l,r in zip(i,j):assert top.get(tuple((a[l]+shifts[r]).tolist()),0)==V[l,r,0]
 print(k,"all 7 columns rebuilt, top matches",len(i),flush=True)
if __name__=="__main__":
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or (1,2,3)):rebuild(k)

