"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from matrix170 import T,z,g,one,nil,weights,blocks,matrices,prepare
def verify(name,level,goal_power):
 coeff=[{}for i in range(9*len(blocks))]
 rows=0
 with (here/name).open()as f:
  for line in f:
   k,deg,j,a,b,d,h,x=map(int,line.split())
   assert k==0 and min(a,b,d,h)>=0 and 0<x<13 and 0<=j<len(coeff)
   assert level or h==0
   n=deg-blocks[j//9]-weights[j%9]-a-2*b-4*d-5*h
   assert n>=0
   m=n,a,b,0,d,0,0
   coeff[j][m]=(coeff[j].get(m,0)+x)%13
   rows+=1
 def normalize(f,n):
  if level:return f
  return T.from_dict({m:v for m,v in f.to_dict().items()if m[0]+m[1]+2*m[2]+4*m[4]==n})
 total=[nil]*9
 for it,mat in enumerate(matrices()):
  for j,row in enumerate(mat):
   u=T.from_dict(coeff[it*9+j])
   for k,x in enumerate(row):total[k]+=u*normalize(x,blocks[it]+weights[j]-weights[k])
  print('finished block',it,'dimension',sum(len(x)for x in total),flush=True)
 if level:assert total==[z**goal_power]+[nil]*8
 else:
  make=prepare()[-1]
  rhs=[z**goal_power*normalize(v,6-weights[k]) for k,v in enumerate(make(g)[0])]
  assert total==rhs
 print(name,rows,'multipliers OK')
if __name__=='__main__':
 if '--main-only'not in sys.argv:verify('edge170.cert',0,42)
 if '--edge-only'not in sys.argv:verify('unit170.cert',1,5)

