"""18-completion theorem for (10,17). Run from MF-01 with python-flint.
Only uses polynomial arithmetic, never divides by Theta before testing it.
"""
from math import comb
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__:raise RuntimeError("enable assertions")
from agent_five.quartic5 import F,D6,W,T,one,nil,z,a,b,c,d,e,g,prod,conv,root
# a,b,c,d,e are now W1...W5; g stands for W6, written u in the proof.
u=g
Qv=prod([one,a,b,c,d,e],[comb(i+3,3)*z**i for i in range(6)],5)
WW=prod([comb(4,i)*(-z)**i for i in range(5)],Qv,9)
assert WW[:6]==[one,a,b,c,d,e]
g0=u-WW[6]
WW[6]=u
args0=(z,*Qv[1:],g0)
assert WW==[p.compose(*args0)for p in W]
U=B=[one]
for i in range(10):
 B=prod(B,WW,9)
 if i<7:U=prod(U,WW,18)
s=(a**13+z**13)/2
f9=-2*B[9]
theta=f9.derivative(6)
K=f9-u*theta
f17=U[17]-s*U[4]
D=D6.compose(*args0)
def col(p,j,i=0):
 return T.from_dict({m[:i]+(0,)+m[i+1:]:int(v)for m,v in p.to_dict().items()if m[i]==j})
def clear(p,n):
 assert p.degrees()[6]<=n
 return sum(col(p,j,6)*(-K)**j*theta**(n-j)for j in range(n+1))
R=clear(f17,2)
rem17=f17%f9
B5=col(rem17,2,6)
assert B5==(D-(10*a*a+b)*theta)/8 and B5.derivative(5)==1
assert rem17.degrees()[0]<=8 and rem17.degrees()[6]==2
assert all(m[0]+9*m[6]<18 for m in (rem17-B5*u**2).monoms())
assert all((m[0]+9*m[6],m[0])<(9,9)for m in (f9-11*z**9).monoms())
assert col(R,18)==4*B5
def verify():
 # Compare Frobenius expansion with ordinary successive square roots.
 Y=[comb(17,i)*(-z)**i for i in range(18)]
 P=prod(Y,Qv,32)
 P[6]+=g0
 P[19]-=2*g0*z**13
 H=root(P,16); C=root(H,8)
 assert f9==conv(C,C,9)-H[9]==F[9].compose(*args0)
 assert -2*f17==conv(H,H,17)-P[17]==F[17].compose(*args0)
 assert theta==10*a**3+3*a*b+2*c and col(K,9)==11
 assert K.degrees()[0]==9 and not K.derivative(6)
 assert f17.degrees()[6]==2 and col(f17,2,6).degrees()[0]==0
 assert D==8*col(f17,2,6)+(9*a*a+7*b)*theta
 assert R.degrees()[0]==18
 t={i:col(R,i)for i in range(13,19)}
 assert D==2*t[18]+(10*a*a+b)*theta
 e0=e-t[18]/4
 assert not e0.derivative(5)
 args=(z,a,b,c,d,e0,u)
 L=a**3+4*a*b+7*c
 M=a**4+2*a*a*b+11*a*c+11*b*b+4*d
 assert t[17].compose(*args)==11*theta*L
 assert t[16].compose(*args)==8*theta*M
 c0=c-L/7
 d0=d-M.compose(z,a,b,c0,d,e,u)/4
 e1=e0.compose(z,a,b,c0,d0,e,u)
 sub=(z,a,b,c0,d0,e1,u)
 assert all(not t[i].compose(*sub)for i in (18,17,16))
 assert theta.compose(*sub)==6*a**3
 assert t[15].compose(*sub)==5*a**6*(a*a+5*b)
 assert t[13].compose(*sub)==4*a**8*(a*a+10*b)
 print('Theta, D6, degrees and five leading coefficients verified')
def seeds():
 counts=[0,0]
 for seed in ((2,8,11,6,0,7),(10,10,4,7,12,0)):
  for t in range(1,13):
   old=[t]+[x*pow(t,i,13)%13 for i,x in enumerate(seed,1)]
   assert not any(h(*old)for h in F.values())
   pt=[t]+[h(*old)for h in W[1:7]]
   assert all(int(h(*pt))==v for h,v in zip(args0,old))
   assert not f9(*pt) and not f17(*pt) and D(*pt)
   counts[bool(theta(*pt))]+=1
   if theta(*pt):
    assert not R(*pt)
   else:
    assert not K(*pt) and col(f17,2,6)(*pt)
 print('both branches replayed on high-row seeds',counts)
if __name__=='__main__':
 verify()
 seeds()

