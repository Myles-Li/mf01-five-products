"""Fixed-W (10,17) high algebra and full last-gate tests, including multiple roots.
Inputs here are F13-valued; all geometric completions are retained.
"""
from pathlib import Path
import sys
from functools import lru_cache
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.ep18 import *
from flint import nmod_mat,ctx
ctx.threads=1
I=nmod_mat([[int(i==j)for j in range(18)]for i in range(18)],13)
O=I*0
def specialize(p,fixed):
 return p.subs(dict(zip('abcde',fixed)))
def algebra(fixed):
 assert len(fixed)==5
 B=int(B5(0,*fixed,0))
 if not B:raise ValueError("B5=0: excluded on zg!=0 by B5unit.cert")
 def terms(p):
  for m,v in specialize(p,fixed).to_dict().items():
   assert not any(m[1:-1])
   yield m[0],m[-1],int(v)
 Z9=list(terms(z**9-f9/11))
 U2=list(terms(u*u-rem17/B))
 @lru_cache(None)
 def reduce(i,j):
  if i<9 and j<2:return tuple(int(k==9*j+i)for k in range(18))
  rule,h,l=(Z9,i-9,j)if i>=9 else (U2,i,j-2)
  ans=[0]*18
  for a,b,c in rule:
   assert (h+a+9*(l+b),h+a)<(i+9*j,i)
   res=reduce(h+a,l+b)
   for k,t in enumerate(res):ans[k]+=c*t
  return tuple(v%13 for v in ans)
 def matrix(i,j):
  return nmod_mat([list(reduce(i+k%9,j+k//9))for k in range(18)],13).transpose()
 Z=matrix(1,0);U=matrix(0,1)
 assert U*Z==Z*U
 def at(p):
  return sum((matrix(i,j)*v for i,j,v in terms(p)),O)
 assert at(f9)==O and at(f17)==O
 return Z,U,at
def high(fixed):
 Z,U,at=algebra(fixed)
 g=at(g0);Y=[at(t)for t in WW]
 P=Y+[O]*23
 for i,t in enumerate(Y):P[13+i]-=Z**13*t
 P[19]-=g*Z**13
 def root(Y,n):
  out=[I]
  for i in range(1,n+1):out.append((Y[i]-sum((out[j]*out[i-j]for j in range(1,i)),O))*7)
  return out
 H=root(P,16);C=root(H,8)
 def sq(x,n):
  return sum((x[i]*x[n-i]for i in range(max(0,n+1-len(x)),min(n+1,len(x)))),O)
 G={n:sq(H,n)-P[n]for n in range(17,30)}
 J={n:sq(C,n)-H[n]for n in range(9,14)}
 L=[]
 for i in range(4):L.append(G[20+i]-sum((L[j]*C[i-j]for j in range(i)),O))
 E={i:G[20+i]-sum((L[j]*C[i-j]for j in range(max(0,i-8),4)),O)for i in range(4,10)}
 c=C[1]*7
 assert J[9]==O and G[17]==O
 rows=[G[18],G[19],L[1]-c*L[0],E[5]-C[1]*E[4]]
 def pi(V):
  v=[V[i]-V[0]*C[i]for i in range(6)]
  return [v[2],v[3],v[5]-c*v[4]]
 j=[J[10],J[11],J[13]-c*J[12]]
 eta=pi([E[i]for i in range(4,10)])
 q=pi([sq(L,i)for i in range(6)])
 e=at(Qv[5])
 return rows,j,eta,q,Z*g*e*L[0],L[0]
def combine(blocks):
 rows=[]
 for row in blocks:
  rows.extend([sum((list(r)for r in line),[])for line in zip(*(p.tolist()for p in row))])
 return nmod_mat(rows,13)
def report(fixed):
 rows,j,eta,q,gate,r=high(fixed)
 cols=[y for x in rows for y in x.transpose().tolist()]
 dim=18-nmod_mat(cols,13).rank()
 # Row/column orientation: each block below maps one source k-vector
 # into four output k-vectors, k=18. The target spans only the unit vector.
 Q=[[M if i==j else O for i in range(4)]for j in range(4)for M in rows]
 Q.extend([[a,-b*2,c,O]for a,b,c in zip(j,eta,q)])
 Q.extend([[O,a,-b*2,c]for a,b,c in zip(j,eta,q)])
 A=combine([list(r)for r in zip(*Q)])
 C=[list(x)for x in A.tolist()]
 target=[int((gate**18)[i,0])for i in range(18)]+[0]*54
 C=nmod_mat([row+[t]for row,t in zip(C,target)],13)
 assert C.rank()-A.rank()in (0,1)
 return dim,72-A.rank(),C.rank()-A.rank()
def run():
 for seed in ((2,8,11,6,0,7),(10,10,4,7,12,0)):
  for t in range(1,13):
   old=[t]+[x*pow(t,i,13)%13 for i,x in enumerate(seed,1)]
   fixed=[int(w(*old))for w in W[1:6]]
   Z,U,at=algebra(fixed)
   v=int(W[6](*old))
   pt=nmod_mat([[pow(t,i,13)*pow(v,j,13)%13 for j in range(2)for i in range(9)]],13)
   assert pt*Z==pt*t and pt*U==pt*v
   res=report(fixed)
   assert res[0]>=1 and res[2]==0
   if t==1:print('seed',fixed,'dim/coker/test',res)
 print('24 seed tests passed')
if __name__=='__main__':run()

