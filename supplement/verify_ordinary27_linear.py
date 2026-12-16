"""Linear equations for G9 and G8 when deg G <= 9, all in characteristic 13."""
import argparse,subprocess
if not __debug__:raise RuntimeError('enable assertions')
from verify_ordinary27_zero import data_gen,wt,conv,prod,root
from frob13 import write13
from math import comb
from frob_square import determinant
def prepare(k):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 W=P[:7+k];I=z**0;o=0*z
 h=root(P,16)
 B=root(h,8);inv=[I]
 for i in range(1,6):inv.append(-conv(B,inv,i))
 V=[I]
 for _ in range(5):V=prod(V,W,7)
 # r[0] is the coefficient of the inhomogeneous part; no constant in R.
 def ff(n):
  r=[I if i==n else o for i in range(7)]
  r[2]=3*h[1]*r[1]/4
  r[6]=-sum(r[j]*inv[6-j]for j in range(1,6))
  return [sum((7+2*i-3*j)*r[j]*h[i-j]for j in range(1,i+1))+r[0]*2*(3-i)*h[i]for i in range(7)]
 base=ff(0)
 cols=[ff(n)for n in (1,3,4,5)]
 rows=[[-base[i]]+[f[i]for f in cols]for i in range(4+k,7)]
 rows.append([-conv(V,base[:4+k],7)]+[conv(V,f[:4+k],7)for f in cols])
 for i in range(k):
  K=2*sum((3-j)*h[j]*comb(15-j,i)*z**(15-j)for j in range(4+k,16))
  rows.append([K]+[sum(f[j]*comb(15-j,i)*z**(k+3-j)for j in range(1,4+k))for f in cols])
 return T,rows,h,B,V,cols,F,L,J,E,q,P

from itertools import combinations
def degree(f):return sum(t*w for t,w in zip(f.monoms()[0],wt))
def linear_rows(k):
 T,rows,h,B,V,cols,F,L,J,E,q,P=prepare(k)
 z,a,b,c,d,e,g=T.gens()
 R=[]
 for i,r in enumerate(rows):
  RHS=r[0]*(g*z**(13 if i<4-k else 1+k))
  R.append([RHS,r[3],r[4]])
 R.extend([[L[3],z**0,0*z],[conv(h,h,24)-P[24],0*z,z**0]])
 R.append([k*(-z)**(1+k)*e*h[16]+2*k*h[k+3]*g*z**13,cols[2][k+3],cols[3][k+3]])
 return T,R,list(F.values())+[L[0],L[2]]

def lin1(k,tag=True):
 T,R,base=linear_rows(k)
 z,_,_,_,_,e,g=T.gens()
 ex=[]
 for ix in combinations(range(len(R)),3):
  f=determinant([R[i]for i in ix])
  if not f:continue
  for v in [z,e,g]:
   while not f%v:f=f//v
  if degree(f)<=25:ex.append(f)
 items=base+ex
 print("k",k,"new weights",[degree(f)for f in ex])
 if tag:write13("tmp/genlin"+str(k)+".txt",items,wt)
 return items

def check(k):
 lin1(k)
 path="tmp/genlin"+str(k)+".txt"
 order=("00000","006500000","060650000")[k-1]
 D=(36,36,37)[k-1]
 result=subprocess.check_output(["tmp/div32.exe",path,"6",str(D),"1","123456",str(len(order)),"eg:"+order],text=True)
 for line in result.splitlines():print(k,line,flush=True)
 want=("zero monomial exponents z,e,g 6 1 1","zero monomial exponents z,e,g 17 0 1","unit at weight 27")[k-1]
 assert result.splitlines()[-1]==want

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("cases",type=int,nargs="*")
 opt=p.parse_args()
 for k in opt.cases or (1,2,3):
  assert k in (1,2,3)
  check(k)
 print("Linear-quotient exclusions OK for",opt.cases or (1,2,3))

