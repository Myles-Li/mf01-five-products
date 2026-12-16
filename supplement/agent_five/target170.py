"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from matrix170 import prepare,g,weights
def make_goals():
 ee,args,ct,cu,matrix,make=prepare()
 goals=[(0,jp)for jp in range(1,7)]
 with (here/'target170.txt').open('w',encoding='ascii')as f:
  print(len(goals),file=f)
  for ip,jp in goals:
   weight=5*ip+6*jp
   rows=make(ee**ip*g**jp)[0]
   data=[]
   for k,p in enumerate(rows):
    for m,x in p.to_dict().items():
     Z,A,B,C,D,E,G=m
     assert not (C or E or G)
     if Z+A+2*B+4*D+weights[k]==weight:data.append((A,B,D,k,int(x)))
   print(weight,len(data),file=f)
   for row in data:print(*row,file=f)
if __name__=='__main__':make_goals()
