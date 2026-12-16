"""Exact endpoint recursion for (12,14). x high at h, low at k; r=h/k unless noted."""
from flint import ctx,nmod_poly,fmpq_poly
from math import comb
from functools import lru_cache
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
R=fmpq_poly([0,1]);r=nmod_poly([0,1],13)
def cv(a):
 return nmod_poly([int(v.p)*pow(int(v.q),-1,13)%13 for v in a],13)
def comb0(j,k):return comb(j,k) if 0<=k<=j else 0
A=[(-1)**j*sum(R**i*comb(13,i)*comb0(11,j-i) for i in range(14))for j in range(25)]
B=[sum(R**i*comb(12+i,i)*comb(10+j-i,j-i) for i in range(j+1))for j in range(8)]
@lru_cache(None)
def co(j,i):
 if j<=7:return R**0*int(i==j)
 if j==19:return -sum(comb(32-n,13)*R**(19-n)*co(n,i) for n in range(19))
 return sum((A[j-i-m] if j-i-m<25 else R*0)*B[m] for m in range(8-i))*(32-i)/(32-j)
def td(j,i):
 return (co(j,i)+(1+R)**13*int(j==i+13)-R**13*int(j==i+26))/13
D={(j,i):td(j,i)for j in range(8,32) if j!=19 for i in [0,2,4,6]}
T={k:cv(v)for k,v in D.items()}
def two(j,i):return T[9,6]*T[j,i]-T[9,i]*T[j,6]
def three(j,i):return two(11,4)*two(j,i)-two(j,4)*two(11,i)


def val(v):return int(v.p)*pow(int(v.q),-1,13)%13
def check():
 # Build all eight monomial completions with k=1; verify Taylor multiplicities.
 # Homogeneity recovers arbitrary k including 0.
 for i in range(8):
  c=[co(j,i)for j in range(32)]
  assert all(q.degree()<=j-i and all(int(v.q)%13 for v in q) for j,q in enumerate(c) if q)
  for a,n in [(R,14),(R**0,12)]:
   for m in range(1,n):
    assert not sum(c[j]*comb(32-j,m)*a**(32-j-m)for j in range(33-m))
 print('eight raw completions: both exact endpoint multiplicities and integrality')
 for i in [0,2,4]:
  assert cv(co(19,i))==r**(6-i)*(1-r**13)
 assert cv(co(19,6))==-2*r**13
 assert [int(T[j,6][0])for j in [9,11,13,15,17]]==[10,12,11,9,3]
 assert all(T[j,6].degree()==0 for j in (9,11,13,15,17))
 A0=[[val(D[j,6][j-6]/13),val(D[j,4][j-4]),val(D[j,2][j-2])]for j in (9,11,13,15,17)]
 assert A0==[[6,1,7],[11,6,5],[8,12,9],[5,10,3],[7,6,12]]
 for j in [0,1]:
  for k in range(j+1,3):assert (A0[1][j]*A0[2][k]-A0[1][k]*A0[2][j])%13
 print('k=o(h) rows',A0)
 assert two(11,4).gcd(two(13,4))==(r+1)**3
 assert three(13,2).gcd(three(15,2))==(r+1)**8
 print('k dominant, ordinary minors',two(11,4).factor())
 E=two(11,4)//(r+1)**3
 assert E==8*(r+4)*(r+5)*(r*r+r+8)
 c=-6*T[9,4]/10
 V13=11*c+6*T[13,4];V15=9*c+6*T[15,4]
 assert E.gcd(V13*(r+1))==1
 f=c*(4-77)/2*V13*(1+r**13)+9*V15*(1+r**13)-8*(1-r**13)*(c+6*r**2)*V13
 assert f%E==2*r**3+2*r**2+2*r+9 and E.gcd(f)==1
 print('simple exceptional determinant numerator modulo E:', f%E)
 def t(j,i):
  if j==19:return co(19,i)
  return D[j,i]
 def b(j,i):return t(9,6)*t(j,i)-t(9,i)*t(j,6)
 def g(j,i):return b(11,4)*b(j,i)-b(j,4)*b(11,i)
 for j in range(11,32,2):
  for i in (4,2,0):
   assert not b(j,i)%(1+R)**3
   if i!=4:assert not g(j,i)%(1+R)**8
 x=1+R
 assert val((b(11,4)//x**3)(-1))==1
 assert [val((g(j,2)//x**8)(-1))for j in [13,19]]==[3,9]
 C=cv(b(11,4)//x**3);U=-cv(b(11,2)//x**3)
 V=-(T[9,4]*U+T[9,2]*C)/10
 W=4*V*C-U**2
 assert not W%(r+1)**2 and int((W//(r+1)**2)(-1))!=0
 print('exact two- and three-row orders 3,8; discriminant defect order 2')
if __name__=='__main__':check()

