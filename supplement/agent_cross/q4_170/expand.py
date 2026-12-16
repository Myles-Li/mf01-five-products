"""Construct R = F13[p,q], a=p+z, b=q."""
from pathlib import Path
import ctypes,os
from flint import nmod_mpoly_ctx,ctx
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
base=Path(__file__).resolve().parent
U=nmod_mpoly_ctx.get(('z','p','q','d','h'),13)
z,p,q,d,h=U.gens()
with (base/'high.txt').open() as f,(base/'relative.txt').open('w')as out:
 top,K,N=map(int,f.readline().split())
 W=list(map(int,f.readline().split()))
 print(K,N,*W,file=out)
 for i in range(N):
  w,k=map(int,f.readline().split())
  v=[{}for _ in W]
  for j in range(k):
   r,A,B,D,H,x=map(int,f.readline().split())
   Z=w-W[r]-A-2*B-4*D-5*H
   assert Z>=0
   v[r][(Z,A,B,D,H)]=x
  polys=[U.from_dict(a).compose(z,p+z,q,d,h)for a in v]
  print(w,sum(map(len,polys)),file=out)
  for r,poly in enumerate(polys):
   for (Z,P,Q,D,H),x in poly.to_dict().items():
    assert W[r]+Z+P+2*Q+4*D+5*H==w
    print(r,Z,D,H,Q,int(x),file=out)
print('relative rows generated')
