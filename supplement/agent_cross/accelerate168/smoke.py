"""Small synthetic certificate check with hidden multiplicities and an odd dimension."""
import os,sys,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from flint import nmod_poly as P
if not __debug__:raise RuntimeError()
base=Path(__file__).resolve().parent
s=P([0,1],13);b=s+5;one=s**0
# In s, s^2-2 has no root in F13 and all three factors have nonzero constants.
D=[(s+1)**2,(s*s-2)**3,(s+4)**2,(s+1)**3,one]
D0=(s+1)**3*(s*s-2)**3*(s+4)**2
def cols(r):
 return r+[sum(((i*j+1)*f for j,f in enumerate(r)),0*s)for i in range(4)]
M=[cols([D[i]*int(i==j)for j in range(5)])for i in range(5)]
R=[cols([one*(j+2)**i + ((i*j)%5)*b**2 for j in range(5)])for i in range(7)]
def read(name):
 raw=Path(name).read_bytes()
 d=len(raw)//14
 return [P(list(raw[i*d:(i+1)*d]),13)for i in range(14)]
def files():
 Path('test.meta').write_text('5 9 7 5 12\n3 2 1 4 0\n'+'0 '*9+'\n'+'12 '*5+'4 '*7+'\n')
 with open('test.bin','wb')as f:
  for row in M+R:
   entries=[v(s-5)for v in row]
   for k in range(7 if row in M else 3):f.write(bytes(int(a[k])for a in entries))
def call(args,want=0):
 c=subprocess.run(args.split(),capture_output=True,text=True)
 if c.returncode!=want:raise RuntimeError((args,c.returncode,c.stdout,c.stderr))
 print(args.split()[1],c.returncode,(c.stdout if not c.returncode else c.stderr).splitlines()[-1])
def check():
 files()
 call('rsolve.exe probe test.meta test.bin t.bin 129 0')
 call('python -B reconstruct.py test.meta t.coef t.bin')
 call('rsolve.exe verify test.meta test.bin t.coef -1',5)
 call('rsolve.exe repair test.meta test.bin t.coef fixed.coef 16')
 call('rsolve.exe verify test.meta test.bin fixed.coef 22')
 F=read('fixed.coef')
 assert F[0]==D0
 for j,d in enumerate(D):
  assert not (F[0]*R[0][j])%d
  for i in range(1,7):
   assert not (F[i+1]*R[i][j]-F[i+7]*R[0][j])%d
 raw=bytearray(Path('test.bin').read_bytes());raw[35*9+8]=(raw[35*9+8]+1)%13
 Path('bad.bin').write_bytes(raw)
 call('rsolve.exe verify test.meta bad.bin fixed.coef 22',4)
 print('probe misses, correction, all-column verification and deliberate nonpivot error passed')
if __name__=='__main__':
 import shutil
 orig=Path.cwd()
 with TemporaryDirectory(dir=base)as work:
  try:
   os.chdir(work)
   for s0 in ['rsolve.exe','reconstruct.py']:shutil.copyfile(base/s0,s0)
   check()
  finally:os.chdir(orig)
