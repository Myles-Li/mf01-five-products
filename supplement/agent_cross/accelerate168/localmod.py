"""Modulus for optional rwatch on nonlinear exceptional factors."""
import os,sys,ctypes
from pathlib import Path
from flint import nmod_poly as P,ctx
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
s=P([0,1],13);one=s**0;zero=s*0
def read(name):
 raw=Path(name).read_bytes();d=len(raw)//14
 assert d>0 and d*14==len(raw)and max(raw)<13
 F=[P(list(raw[i*d:(i+1)*d]),13)for i in range(14)]
 assert F[0][0] and all(F[2:8])
 return F
def val(f,q):
 j=0
 if not f:return 10**8
 while not f%q:f=f//q;j+=1
 return j
def depth(F,q):
 t=val(F[0],q)
 r=t
 for h,c in zip(F[2:8],F[8:]):
  v=val(h,q)
  r=max(r,v,t+v-val(c,q))
 return r+1
def exceptional(F):
 d=F[0];x=one
 for h in F[2:8]:x=(x*h)%d
 d=d.gcd(x);lin=s**13-s
 while (a:=d.gcd(lin)).degree()>0:d=d//a
 return d
def write(file,mod):
 assert 0<mod.degree()<=512 and int(mod.leading_coefficient())==1 and mod[0]
 with open(file,'x')as f:print(mod.degree(),*list(map(int,mod))[:-1],file=f)
def main(inp,out,slack=2):
 F=read(inp);m=exceptional(F);print('joint nonlinear gcd degree',m.degree(),flush=True)
 if m.degree()==0:
  print('No high-degree factor seen on these probes. No modulus required.');return
 if m.degree()>256:raise SystemExit('exceptional degree unexpectedly large, inspect before recording')
 pi=one
 for q,_ in m.factor()[1]:
  d=depth(F,q)
  print('irreducible',q,'required depth',d,'additional',slack,flush=True)
  pi*=q**(d+int(slack))
 print('record degree',pi.degree(),flush=True);write(out,pi)
if __name__=='__main__':main(*sys.argv[1:])
