"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.qr81_project import np,wt,rw0,stack,ev
import subprocess
def coeff(v,t):
 # Exact integer expansion of z^i a^j b^k at z=1, b=a^2+t.
 import math
 rows=np.zeros((52,3,81),np.int32)
 for i,j,z,a,b,x in v.tolist():
  for l in range(b+1):
   rows[z+2*l,i,j]+=math.comb(b,l)*pow(t,l,13)%13*x
 return (rows%13).astype(np.uint8)

def run(t,variant=False):
 raw=here/'qr35_raw.bin'
 tmp=here/'qr35_check.bin'
 assert not raw.exists() and not tmp.exists()
 try:
  a0=[str(here/'qr81_row.exe'),str(here/'qr81_matrix.bin'),str(raw),str(t),'43']
  a1=[str(here/'qr35_row.exe'),str(tmp)]
  if variant:
   a0.append('reverse');a1.append('reverse')
  old=subprocess.check_output(a0,text=True,timeout=10)
  if 'residual 0 'in old:
   return old.strip(),'by inclusion residual 0 (already full)'
  v=np.frombuffer((here/'qr35.bin').read_bytes(),np.uint8).reshape((-1,6))
  with raw.open('rb')as f:
   assert f.read(81)==wt.astype(np.uint8).tobytes()
   assert f.read(287)==rw0.astype(np.uint8).tobytes()
   m=np.zeros((52,290,81),np.uint8)
   m[:43,:287]=np.frombuffer(f.read(),np.uint8).reshape((43,287,81))
  m[:,287:]=coeff(v,t)
  assert (ev(v,52,3,t)==m[:,287:]).all()
  tmp.write_bytes(wt.astype(np.uint8).tobytes()+rw0.astype(np.uint8).tobytes()+bytes([46,49,51])+m.tobytes())
  data=subprocess.check_output(a1,text=True,timeout=10)
  return old.strip(),data.strip()
 finally:
  raw.unlink(missing_ok=True)
  tmp.unlink(missing_ok=True)

def check(t,rerun=False,rev=False):
 path=here/('qr35_'+str(t)+('_reverse' if rev else '')+'.log')
 if rerun:
  r0,r1=run(t,rev)
  path.write_text(r0+'\n'+r1+'\n',encoding='ascii')
 else:r0,r1=path.read_text(encoding='ascii').splitlines()
 print(t,r0,r1,flush=True)
 assert ('residual '+str({4:1,7:2}.get(t,0))+' ')in r0
 assert 'residual 0 'in r1

if __name__=='__main__':
 values=[int(i)for i in sys.argv[1:]if i.isdigit()]
 for t in values or range(13):
  check(t,'--rerun' in sys.argv,'--reverse' in sys.argv)

