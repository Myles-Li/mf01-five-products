"""Small, exact checks of local saturation with repeated nonlinear factors."""
import os,sys,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from saturate import *
base=Path(__file__).resolve().parent
q=s*s-2
b=s+5
def cols(r):
 return r+[sum(((i*j+1)*f for j,f in enumerate(r)),zero)for i in range(4)]
R=[cols([one*(j+2)**i + ((i*j)%5)*b**2 for j in range(5)])for i in range(7)]
def test(k):
 D=[q**3]+[q**2]*(k-1)+[one]*(5-k)
 M=[cols([D[i]*int(i==j)for j in range(5)])for i in range(5)]
 Path('test.meta').write_text('5 9 7 5 12\n3 2 1 4 0\n'+'0 '*9+'\n'+'12 '*5+'4 '*7+'\n')
 with open('test.bin','wb')as f:
  for row in M+R:
   entries=[v(s-5)for v in row]
   for j in range(7 if row in M else 3):f.write(bytes(int(a[j])for a in entries))
 # Deliberately omit two powers of q on all rows.
 with open('trial.coeff','wb')as f:
  for p in [q]*8+[zero]*6:f.write(bytes([int(p[i])for i in range(9)]))
 write('test.mod',q**5)
 r=subprocess.run([str(base/'rwatch.exe'),'repair','test.meta','test.bin','trial.coeff','fixed.coeff','16','test.mod','test.res'],check=True)
 initial,final=read('trial.coeff'),read('fixed.coeff')
 assert final[0]==q**3
 m=q**4
 X=row_residues(initial,final,loadres('test.res'),m)
 for i,row in enumerate(X):
  for j in range(9):
   assert sum((v*r[j]for v,r in zip(row,R)),zero)%m==sum((v*r[j]for v,r in zip(row[7:],M)),zero)%m
 [(qq,A)]=list(branches(initial,final,'test.res'))
 assert qq==q and A and len(A[0])==k
 for j in range(k):
  y=[r[j]%q for r in R[1:]]
  for x,exp in zip(A,y):
   if k==1:assert x[0]==exp
   if k==2:
    free=next(i for i,a in enumerate(A)if a==[zero,one])
    assert (x[0]+x[1]*y[free])%q==exp
 print('saturated',k,'free parameters',k-1,'coordinates',A,flush=True)
if __name__=='__main__':
 orig=Path.cwd()
 for i in (1,2):
  with TemporaryDirectory(dir=base)as path:
   try:
    os.chdir(path);test(i)
   finally:os.chdir(orig)
