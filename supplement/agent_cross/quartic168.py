"""Vanishing endpoint difference after first quartic blowup. W=(X^2+aX+b)^2+cX+d."""
from flint import ctx,nmod_mpoly_ctx
from pathlib import Path
import os,sys,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_ordinary27_zero import root,conv
R=nmod_mpoly_ctx.get(('a','b','c','d','e','g'),13)
a,b,c,d,e,g=R.gens()
I=1+0*a
M=[I,2*a,a*a+2*b,2*a*b+c,b*b+d]
v=sum((-1)**i*m for i,m in enumerate(M))
P=[sum((m*(-1)**(i-k) for k,m in enumerate(M)if 0<=i-k<=12),0*a) for i in range(22)]
Y=root(P,15)
W=[conv(Y,Y,j)-P[j]for j in range(16,22)]
def write0(path,U):
 with Path(__file__).with_name(path).open('w',encoding='ascii') as h:
  print(13,len(U),file=h)
  for k,w in U:
   print(k,len(w),file=h)
   for m,y in w.to_dict().items():
    assert sum((i+1)*u for i,u in enumerate(m))<=k
    print(*m,int(y),file=h)
if __name__=='__main__':
 print([len(w)for w in W])
 for key,var in [('c',c),('d',d)]:
  write0('quart'+key+'.in',[(5,e-v),(6,g-var)]+[(j+16,w) for j,w in enumerate(W)])

