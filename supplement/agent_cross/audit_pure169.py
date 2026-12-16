"""Independent exact/weighted check for agent_gate/QUARTIC_PURE169 sections 4-4.3.
Work over Q before reduction and use the explicit power 7 for a square root mod 13.
Run with python -B from MF-01 with local tmp/deps on PYTHONPATH.
"""
from flint import fmpq,fmpq_mpoly_ctx,nmod_mpoly_ctx,nmod_mat,nmod_poly,ctx
from math import comb
from fractions import Fraction
import os,ctypes
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError('assertions required')
def rational():
 # Laurent root by monic high cancellation in independent coefficient symbols.
 T=fmpq_mpoly_ctx.get(('sigma','a','b','c','d','e','f','g','i'))
 z,a,b,*rest=T.gens();o=0*z
 S=[z**0,z**0,2*a*z,b*z**2]+[k*z**(3+j)for j,k in enumerate(rest)]
 B=[z**0]+[o]*8
 def prod(j):return sum((B[k]*B[j-k]for k in range(max(0,j-8),min(j,8)+1)),o)
 for j in range(1,9):B[j]=(S[j]-prod(j))/2
 f=prod(9)-S[9]
 c0=fmpq(-715,32768);c1=fmpq(429,1024)
 P,R=divmod(f-c0-c1*a*z,z**2)
 assert not R and c1/c0==fmpq(-96,5)
 assert all(int(x.q)%13 for x in P.coeffs())
 # Test derivative -1 and a^2 prior to fixing a.
 assert all(int(t.p)%13==0 for t in (P-a*a+b).subs({'sigma':0}).coeffs())
 print('f9 =',c0,'+',c1,'a sigma + sigma^2(a^2-Q13 + O(13,sigma))')
def weighted():
 # Solve the linearized low part by inverting (1+y)^2 modulo y^13.
 T=nmod_mpoly_ctx.get(('sigma','d','g'),13);s,d,g=T.gens();O=0*s;I=s**0
 def cut(poly,n=11):
  return T.from_dict({m:v for m,v in poly.to_dict().items()if 3*m[0]+m[1]+5*m[2]<=n})
 def coeff(A,B,i):
  return sum((A[j]*B[i-j]for j in range(max(0,i-len(B)+1),min(i+1,len(A)))),O)
 def ninth(Q):
  A=[I,I]+[s**(j-1)*Q[16-j]for j in range(2,10)]
  V=[I]
  for _ in range(7):V=[cut(coeff(A,V,j),17)for j in range(10)]
  f9,r=divmod(-2*V[9],s**2)
  assert not r
  return cut(f9+g)
 inv=[(-1)**j*(j+1)*I for j in range(13)]
 assert inv[11]==I
 Q=[O]*11+[d,O,I,2*I,I,s]
 for _ in range(12):
  E=[O]+[-cut(coeff(Q,Q,13+i))/2 for i in range(1,13)]
  E[0]=-coeff(E,inv,11)
  U=[cut(coeff(E,inv,i))for i in range(13)]
  assert not U[11]
  Q=[cut(v+u)for u,v in zip(U,Q)]+[Q[13]+ninth(Q)]+Q[14:]
 assert not ninth(Q) and Q[11]==d
 assert not any(cut(coeff(Q,Q,i))for i in range(14,26))
 V=[d**2,11*s*d**2+8*d**5,3*s*s*d**2+s*d**5,9*s**3*d**2+12*s*s*d**5+12*s*d**8+2*d**11+12*d**4*g]
 for j in range(13):assert not Q[j]%d
 for j,Y in enumerate(V,9):
  assert cut(coeff(Q,Q,j),2+3*(j-9))==Y
  print('C',j,Y)
 # The only occurrence of g at these weights has degree-weight 9.
 # Replacing g by g*(1-96*s/5) changes no term through weight 11.
 assert cut(V[3].compose(s,d,g*(1-96*s/5)))==V[3]
def coltest():
 # Direct outer S and B; t=q/p in quartic projection.
 u=nmod_poly([0,1],13)
 S=u**15*(u+1)
 B=u**8
 for j in range(7,-1,-1):B+=(S-B*B)[8+j]*u**j/2
 J=B*B-S
 def pi(f):
  g=f%B
  return [g[6],g[5],g[3]-B[7]*g[4]/2]
 def rows(f):
  L,E=divmod(f,B)
  return (L[3]-B[7]*L[4]/2,E[7])
 def det(v,w,p):
  return sum(v[i]*(w[i-2]*p[i-1]-w[i-1]*p[i-2])for i in range(3))
 def cr(a,b):return a[0]*b[1]-a[1]*b[0]
 a,b=rows(u**12),rows(u**11);d=cr(a,b)
 assert d==12
 j,m=pi(J),pi(u**4*(u+1)**2)
 for r in range(13):
  E=u**9+r*u**10
  W=d*E+cr(b,rows(E))*u**12+cr(rows(E),a)*u**11
  assert not any(rows(W))
  L=W//B;L-=L[0]
  e,q=pi(W),pi(L*L)
  y=det(j,q,m)
  R=y*y-4*det(j,e,m)*det(e,q,m)
  assert int(R)==(10+7*r*r+8*r**3+2*r**4)%13
  if r==0:y0=y; assert y0
  assert y==y0*(1+r+r*r)
  F=u**9+(11+8*r)*u**10+(3+r)*u**11
  xx,yy=rows(F)
  assert int(6*xx-9*yy)==(4*r+7)%13
 assert (10+7*u*u+8*u**3+2*u**4).gcd(1+u+u*u)==1
 v=11+8*u
 assert (10+7*v*v+8*v**3+2*v**4).gcd(4*u+7)==1
 print('degree <=4 outer projection and linear obstruction confirmed')
def scales():
 # 18chi+11n=20chi+5n=1, l=R+chi. Fractions here are exact.
 n=Fraction(1,65);c=3*n;R=Fraction(1,5);l=R+c
 assert 18*c+11*n==20*c+5*n==21*c+2*n==1 and 3*n<l
 assert min(l,1-15*c)+19*c>1+c
 assert 1+R>1+c and (-10-40)%13==2
if __name__=='__main__':rational();weighted();coltest();scales()


