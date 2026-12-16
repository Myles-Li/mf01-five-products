from pathlib import Path
from itertools import combinations
import sys,ctypes,os
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.finite169 import base,det,gcd_all,minors
from lastgate import forms
from verify_ordinary27_zero import root
if not __debug__:raise RuntimeError()
def init():
 (t,s,x,u),F18,C0,F=base(extra=True)
 I=t**0
 o=0*t
 charts={
 'A':(-3*I,3+t,-1-t),
 'B':(3*t,3*t*t,t**3),
 'C':(-1+2*t,t*t-2*t,-t*t),
 'D':(t-2,1-2*t,t)}
 for tag,(a,b,c)in charts.items():
  def at(f):return f.compose(a,b,c,u)
  assert not at(F18)
  P=[o]*33
  for j,h in enumerate((I,a,b,c)):P[2*j]=h;P[26+2*j]=-h
  _,L,_,_,_=forms(P[:32])
  j,e,q=map(at,C0)
  yield t,tag,(j,e,q,L),[[at(f)for f in row]for row in F]
def select(rows,indices):return [[r[i]for i in indices]for r in rows]
def rankgcd(rows,columns=None):
 M=select(rows,columns)if columns is not None else rows
 for r in range(min(len(M),len(M[0])),0,-1):
  gcd=M[0][0]*0
  for s in combinations(range(len(M)),r):
   for t in combinations(range(len(M[0])),r):
    f=det([[M[i][j]for j in t]for i in s])
    gcd=gcd.gcd(f+0*M[0][0])
    if gcd==1:return r,'unit'
  if gcd:return r,gcd.factor()
 return 0,None
if __name__=='__main__':
 for t,tag,(j,e,q,L),R in init():
  print('family',tag,'j,e,q,L',j,e,q,L)
  H=R[:5]
  mat=H+[R[11],R[5],R[8],R[6],R[9]]
  print('matrix odd H,L1,j2,j3,e2,e3')
  for r in mat:print([str(x)for x in r])
  M=range(5)if tag=='B'else range(6)
  for name,add in [('hi',[]),('small',[R[11]]),('other',[R[5],R[8]]if not j else [[e*v-j*w for v,w in zip(R[i],R[i+1])]for i in (5,8)]),('all',mat[5:])]:
   print(name,rankgcd(H+add,M))

