"""Generate only the six high-order rows and scalar targets for the 176 chart."""
import sys,ctypes,os
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent))
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
from cut176 import *
from matrix176 import prepare
weights=(0,3,6,9,12,15,18,6,12)
Rweights=(17,19,21,25)
Q=z**5+a*z**4+b*z**3+c*z**2+d*z+e
coord=(b-10*z*z,c-12*z**3,d-9*z**4,e-7*z**5,g-8*z**6)
def goals():
 yield from (g,g*g,g*e,g*Q,g*Q*e)
 for power in (1,2):
  for y in coord:
   yield g*Q*y**power
 for power in (1,2):
  for y in coord:
   yield g*g*Q**2*y**power
def write(f,w,vec):
 print(w,sum(len(p)for p in vec),file=f)
 for k,x in enumerate(vec):
  for m,v in x.to_dict().items():
   assert m[3]==m[5]==m[6]==0
   r=w-weights[k]-m[0]-m[1]-2*m[2]-4*m[4]
   assert r>=0 and r%5==0
   print(k,m[1],m[2],m[4],r//5,int(v),file=f)
if __name__=='__main__':
 ee,args,ct,cu,matrix,gate,make=prepare(True,1)
 with (base/'high.txt').open('w')as f:
  print(96,9,36,file=f)
  print(*weights,file=f)
  for w,bk in zip(Rweights,matrix()):
   for k,col in enumerate(bk):write(f,w+weights[k],col)
 with (base/'goals.txt').open('w')as f:
  print(len(list(goals())),file=f)
  for y in goals():write(f,degree(y),make(y.compose(z,a,b,c,d,ee,g))[0])
 print('high and goals generated')
