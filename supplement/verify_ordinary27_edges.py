"""Exclude vanishing of j or q in the three ordinary charts."""
import argparse,subprocess
from itertools import combinations
from verify_ordinary27_linear import prepare,degree,conv,write13,wt,determinant
if not __debug__:raise RuntimeError("enable assertions")
def edge(k,kind):
 T,rows,h,B,V,cols,F,L,J,E,q,P=prepare(k)
 z,a,b,c,d,e,g=T.gens()
 cB=B[1]/2; p=(B[2]-cB**2)/2;t=(B[3]-2*cB*p)/2
 small=2*p*t-cB*p**2-2*cB**2*t-B[5]+cB*B[4]
 assert q[0]-2*L[0]*(L[2]-p*L[0])==2*cB*L[0]*F[21]+F[21]**2
 if kind=='j':
  items=list(F.values())+J
 elif kind=='q':
  items=list(F.values())+[small,L[2]-L[0]*p,L[3]-L[0]*t]
 else:raise ValueError(kind)
 return items

def quad(k):
 T,rows,h,B,V,cols,F,L,J,E,q,P=prepare(k)
 z,a,b,c,d,e,g=T.gens()
 R=[]
 for i,r in enumerate(rows):
  RHS=r[0]*(g*z**(13 if i<4-k else 1+k))
  R.append([RHS]+r[2:])
 I=z**0;o=0*z
 R.extend([[L[2],I,o,o],[conv(h,h,23)-P[23],o,I,o],[conv(h,h,24)-P[24],o,o,I]])
 R.append([k*(-z)**(1+k)*e*h[16]+2*k*h[k+3]*g*z**13]+[col[k+3]for col in cols[1:]])
 R=[[r[0],r[1]+5*B[1]*r[2]/4,r[3]]for r in R]
 ex=[]
 for ix in combinations(range(len(R)),3):
  f=determinant([R[i]for i in ix])
  if not f:continue
  for v in [z,e,g]:
   while not f%v:f=f//v
  if degree(f)<=25:ex.append(f)
 items=list(F.values())+[L[0]]+ex
 items+=[2*L[3]-B[1]*L[2]/2]
 return items

plans={
 '1j':(30,"006500","22 0 1"),'2j':(33,"060560000","12 0 1"),'3j':(33,"060560000","12 0 1"),
 '1q':(33,"060560000","1 0 1"),'2q':(35,"06056000",11),'3q':(35,"06056000","22 0 1"),
 '1s':(36,"0065000",30),'2s':(37,"060650000","16 0 1"),
 '3s':(38,"06006000000",37),
}
def check(key):
 k=int(key[0])
 D,order,end=plans[key]
 target='tmp/edge'+key+'.txt'
 eq=quad(k)if key[1]=='s'else edge(k,key[1])
 write13(target,eq,wt)
 result=subprocess.check_output(["tmp/div32.exe",target,"6",str(D),"1","123456",str(len(order)),"eg:"+order],text=True).splitlines()
 for line in result:
  if 'dim_bound'not in line:print(key,line,flush=True)
 want="unit at weight "+str(end)if isinstance(end,int)else "zero monomial exponents z,e,g "+end
 assert result[-1]==want
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("keys",nargs="*")
 opt=p.parse_args()
 for key in opt.keys or plans:check(key)
 print("All requested edge exclusions OK:",opt.keys or list(plans))

