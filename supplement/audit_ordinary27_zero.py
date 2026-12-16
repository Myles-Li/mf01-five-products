"""Independent short-series and endpoint checks for ORDINARY27_ZERO.md."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx
from math import comb
def reversal():
 T=nmod_mpoly_ctx.get(('y','m','a','b','c','d','e','f'),13)
 y,m,*v=T.gens()
 H=1+sum(u*y**i for i,u in enumerate(v,1));W=H*H
 # In reversed coordinates R=G/(gamma*x^13).
 R=m*y**5*(1+v[0]*y/2)
 N=6*W-y*W.derivative(0)
 rhs=N+W*(13*R-y*R.derivative(0))-N*R
 f=2*(3*H-y*H.derivative(0))+2*m*y**5+9*v[0]*m*y**6/2
 assert not (H*f-rhs)%y**7
 print("universal reversed identity through six checked")
def jets(k):
 T=nmod_mpoly_ctx.get(('x','s','m','z','a','u','v','q0','q1','q2','q3','q4'),13)
 x,s,m,z,a,u,v,*q=T.gens()
 Q=x**5+sum(c*x**j for j,c in enumerate(q))
 A=(x-z)**(k+1)*Q+u*x**k
 S=x**16+a*x**15+v*x**3+s*x
 N=x*A.derivative(0)-k*A
 F=2*x*A*S.derivative(0)-N*S
 assert not (F-2*u*x**(k+1)*S.derivative(0))%(x-z)**k
 # Cancel SM' terms in the integrating-factor identity before raising A to any power.
 h=(7,1,8)[k-1]
 assert 2*h%13==k and (h+32+6*k-7)%13==12
 assert 2*(x*A*S.derivative(0)+h*A*S+6*x*A.derivative(0)*S)==F
 # The constraints use Taylor coefficients after multiplying by z^i.
 for j in range(4+k):
  for i in range(k):
   # binomial for both positive and negative exponents
   def choose(n,r):return comb(n,r)if n>=0 else (-1)**r*comb(-n+r-1,r)
   assert (choose(15-j,i)-choose(2-j,i))%13==0
 if k==3:
  R=9*a/4
  K0=m*z**9*(z+R);K1=m*z**9*(-3*z-4*R);K2=m*z**9*(6*z+10*R)
  assert 4*K0+K1==m*z**10
  assert not 6*K0+4*K1+K2
  assert not z*(3*K0+K1)+R*(4*K0+K1)
 print('jets and integrating factor',k)
if __name__=='__main__':
 reversal()
 for k in (1,2,3):jets(k)

