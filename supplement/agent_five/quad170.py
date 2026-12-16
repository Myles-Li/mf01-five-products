"""Score 170, quadratic quotient.  At most two candidates after fixing Q's first four slots.
Run from MF-01 with tmp/deps on PYTHONPATH and Python assertions enabled.
"""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,wt,write13
from itertools import combinations
if not __debug__:raise RuntimeError("enable assertions")

def independent(T):
 # Generate P^vee from the two endpoints. Use Frobenius powers for both roots.
 z,a,b,c,d,e,g=T.gens()
 unit=z**0
 def coeff(p,q,n):
  return sum((p[i]*q[n-i] for i in range(max(0,n+1-len(q)),min(n+1,len(p)))),0*z)
 def prod(p,q,n):return [coeff(p,q,i)for i in range(n+1)]
 W=prod([unit,-4*z,6*z*z,-4*z**3,z**4],[unit,a,b,c,d,e],9)
 W[6]+=g
 P=W+[0*z]*3+[-z**13*t for t in W]+[0*z]*10
 P[19]-=z**13*g
 assert len(P)==33
 p2=prod(P,P,16)
 p3=prod(p2,P,16)
 p4=prod(p2,p2,16)
 H=prod(p4,p3,16)
 for i in range(13,17):H[i]-=P[1]**13*H[i-13]/2
 B=prod(prod(p4,p4,9),p2,9)
 assert prod(H,H,16)==P[:17]
 assert prod(B,B,9)==H[:10]
 G={i:coeff(H,H,i)-P[i] for i in range(17,26)}
 return {9:-2*B[9],17:G[17],18:G[18],19:G[19],20:G[20],
         21:G[21]-3*B[1]*G[20]/2,25:coeff([G[i]for i in range(20,26)],p3,5)}

def setup():
 T,X,L,J,E,q,P=data_gen(3)
 z,a,b,c,d,e,g=T.gens()
 X[20]=L[0]
 assert X==independent(T)
 D=X[9]//g
 A=X[9].derivative(5)
 R=X[9]-A*e-D*g
 assert D==8*z**3+12*z*z*a+11*z*a*a+6*z*b+10*a**3+3*a*b+2*c
 assert A==3*z*a**3+10*z*a*b+11*z*c+2*a**4+4*a*a*b+3*a*c+8*b*b+2*d
 assert A.derivative(4)==2*z**0 and A.degrees()[-2:]==(0,0)
 assert D.degrees()[-3:]==(0,0,0) and R.degrees()[-2:]==(0,0)
 base=[X[i]for i in (9,17,18,19,21,25,20)]+[D]
 # Reuse the variable slots in ascending weight order as (z,a,tau,b,c,e,rho).
 seq0=[z,a,c,d,0*z,e,g]
 DD=D.compose(*seq0)
 dsub=-(A.compose(*seq0)+DD*b)/2
 seq=[z,a,c,d,dsub,e,b*e+g]
 assert not A.compose(*seq)+DD*b
 Y={i:r.compose(*seq) for i,r in X.items()}
 assert Y[9]==R.compose(*seq)+DD*g and not Y[9].degrees()[5]
 assert Y[20]//e**4==8*z**0
 weights=(1,1,1,2,3,5,6)
 def deg(p):return sum(u*v for u,v in zip(p.monoms()[0],weights))
 def rem(r):
  while r and r.degrees()[5]>=4:r-=(r//e**4)*Y[20]/8
  return r
 def cf(r,i):return r//e**i%e
 ids=(17,18,19,21,25)
 rows={i:rem(Y[i]) for i in ids}
 assert all(r.degrees()[5]<=3 and deg(r)==i for i,r in rows.items())
 minors=[]
 for i,j in combinations(ids,2):
  for k,l in combinations(range(4),2):
   w=i+j-5*(k+l)
   if w>18:continue
   p=cf(rows[i],k)*cf(rows[j],l)-cf(rows[i],l)*cf(rows[j],k)
   if not p:continue
   assert k in (1,2) and l==3
   assert deg(p)==w and not p.degrees()[5]
   minors.append(p)
 assert len(minors)==12
 # e now stores the auxiliary coordinate z^2*D. In the second case, g stores z^5*tau.
 nonzero=[e-z*z*DD,Y[9]]+minors
 zero=[r.subs({'g':0})for r in nonzero]+[g-z**5*b]
 return [(base,wt),(nonzero,weights),(zero,weights)]

plans=[
 ('k3_D',39,'123456','0605600','variable 6 unit at weight 6'),
 ('k3_short18_5',25,'112356','050','zero monomial exponents z,e,g 11 0 2'),
 ('k3_short18_5tau',25,'112356','050','zero monomial exponents z,e,g 2 0 3')]
def check(variant=None):
 for (forms,w),(tag,cap,weights,order,last) in zip(setup(),plans):
  p=here/(tag+'.txt')
  original=p.read_bytes() if p.is_file() else None
  write13(p,forms,w)
  if original is not None:assert p.read_bytes()==original
  log=here/(tag+str(cap)+(variant or '')+'.log')
  if variant is not None:
   exe='tmp/down'+variant+'13.exe'
   cmd=[exe,str(p),'6',str(cap),'1',weights,str(len(order)),'eg:'+order]
   out=subprocess.check_output(cmd,text=True,timeout=26)
   log.write_text(out,encoding='utf8')
  else:out=log.read_text(encoding='utf-8-sig')
  assert out.splitlines()[-1]==last
  print(tag,len(forms),'rows,',out.splitlines()[-1],flush=True)

if __name__=='__main__':
 check('cross' if '--cross' in sys.argv else '' if '--rerun' in sys.argv else None)

