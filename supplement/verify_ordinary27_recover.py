"""All three charts. Recover the y^7 coefficient, using the y^(13+k) row."""
from pathlib import Path
import subprocess
import sys
if not __debug__: raise RuntimeError("enable assertions")
from verify_ordinary27_zero import *
from verify_ordinary27_linear import degree
def pencil(k):
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 H=root(P,16); C=root(H,8)
 W=P[:7+k];o=0*z;one=z**0
 U=[one]
 for _ in range(5):U=prod(U,W,18)
 corr=(W[1]**13+z**13)/2
 U=[f if j<13 else f-corr*U[j-13]for j,f in enumerate(U)]
 def rhs(i):
  return sum(((3*j-2*(i+19))*W[j]*H[i+19-j]for j in range(i+3,len(W))),o)
 V0=[o if i<3 else rhs(i)+(2*(i-3)*g*z**13*H[i]if i<17 else o)for i in range(19)]
 V1=[o,6*one,W[1]]+[o]*16
 def solve(V):
  M=prod(U,V,18)
  A=prod(W,[f/(7-i)if i!=7 else o for i,f in enumerate(M)],18)
  t=[]
  for i in range(7):t.append(A[i]-conv(C,t,i))
  return A,t,M[7]
 A,s,K7=solve(V0);B,t,D7=solve(V1)
 A[13]+=g*z**26
 return T,F,P,W,C,L,J,E,q,A,B,s,t,K7,D7

def recover(k):
 T,F,P,W,C,L,J,E,q,A,B,s,t,K,D=pencil(k)
 z,a,b,c,d,e,g=T.gens()
 cb=C[1]/2
 th=F[9].derivative(6)
 p=(C[2]-cb**2)/2
 h=C[3]/2-cb*p
 N=p*(2*t[4]-cb*p)-2*cb**2*t[4]-C[5]+cb*C[4]
 assert t[3]==p and t[4]==h-2*th
 tau4=3*a*a+5*b+2*(k+1)*z*a+(4,3,0)[k-1]*z*z
 assert N==2*t[6]+th*tau4
 assert W[6+k]==(-z)**(k+1)*e
 assert all(not f%(z*z) for f in A)
 assert degree(t[6])==5 and degree(D)==6
 assert degree(s[6])==25 and degree(K)==26
 path=f'tmp/rec67_{k}.txt'
 if Path(path).exists():ref=Path(path).read_bytes()
 else:ref=None
 write13(path,list(F.values())+[t[6],D],wt)
 if ref is not None:assert Path(path).read_bytes()==ref
 exe='downcross13' if '--cross' in sys.argv else 'down13'
 result=subprocess.check_output(['tmp/'+exe+'.exe',path,'6','36','1','123456','7','eg:0605600'],text=True).splitlines()
 print('k =',k,exe,*result[-2:],flush=True)
 assert result[-1]==('variable 6 unit at weight 6' if k==3 else 'zero monomial exponents z,e,g 0 1 1')
 assert int(result[-2].split()[3])==(1260,1348,1376)[k-1]
 # Exact scalar regression, using high-line solutions, including a zero-e
 # and a zero-g test for k=3. Only use the solved form when W[-1] is a unit.
 H=root(P,16)
 Y=[conv(H,H,19+i)-P[19+i]for i in range(14)]
 seeds=[[(7,5,2,1,6,2)],[(1,10,12,9,7,8)],[(2,8,11,6,0,7),(10,10,4,7,12,0)]][k-1]
 for seed in seeds:
  for scale in range(1,13):
   pt=[scale]+[f*pow(scale,n,13)%13 for n,f in enumerate(seed,1)]
   ev=lambda p:int(p(*pt))
   assert not any(ev(f)for f in F.values())
   r=ev(Y[1])
   assert not (ev(K)+ev(D)*r)%13 and not (ev(s[6])+ev(t[6])*r)%13
   Z=[(ev(h)+r*ev(b))%13 for h,b in zip(A,B)]
   sig=(ev(Y[7])-Z[7])%13
   if ev(W[-1]):
    assert (-Z[13+k]*pow(ev(W[-1]),-1,13))%13==sig
   for i in range(19):
    f=Z[i]+(ev(W[i-7])*sig if i>=7 and i<7+len(W)else 0)
    assert f%13==(ev(Y[i]) if i<14 else 0)
 print('Exact moments and all 19 coefficients OK',k,flush=True)
if __name__=='__main__':
 for k in (1,2,3):recover(k)

