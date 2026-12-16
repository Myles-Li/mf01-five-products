"""Finite (11,16): both remaining factors at the left endpoint."""
from verify_finite27_square import (endpoint,kernel6,chunk,x,a,b,I,o,cf,nmod_mat,rank)
from fractions import Fraction
if not __debug__:raise RuntimeError("enable assertions")

def first():
 ids,F,j,G,L,E,last=endpoint(11,2,0)
 v,l,e,q=kernel6(G,L,E,last)
 assert v==[11,1,10,3,9,1] and e==[6,7,3] and q==[4,6,4]
 assert (6*6-7*4)%13
 B=x**4*(x-1)**4
 def col(g):
  J=chunk(g%B)
  return [int(J[k](0,0,0))for k in (7,6,5)]+[int((J[3]-cf(B,7)/2*J[4])(0,0,0))]
 M=nmod_mat([col(B**2//x**i)for i in range(5,9)],13).transpose()
 assert int(M.det())==11
 assert (M.inv()*nmod_mat(4,1,[0,6,7,3],13)).tolist()==[[8],[6],[10],[11]]
 print("two successive defect tests",v,e,q)

def directions():
 P=(1+a*x)**10*(1+x)**7
 assert cf(P,5).gcd(cf(P,6)).gcd(cf(P,7))==(a-1)**5
 assert cf((1+x)**10,5)
 D=1+x+a*x**2+b*x**3
 C=D**4
 assert cf(C,6)[0,0,1]==4
 assert cf(C,6)[0,2,0]==6
 assert cf(C,7)[0,0,1]==0
 C=(1+x+a*x**2+5*a**2*x**3+10*a**3*x**4)**4
 assert not cf(C,6)%a**3 and not cf(C,7)%a**4
 assert cf(C,8)%a**5==6*a**4 and not cf(C,9)%a**5
 assert all(not cf(C,j)%a**4 for j in range(8,17))
 print("fourth-power direction, first term of C8 is 6")

def cube():
 # V=1+a*y^2+b*y^3.
 V=1+a*x*x+b*x**3
 assert cf(V**10,5)==-a*b and cf(V**10,6)==3*a**3+6*b**2
 v=Fraction(1)
 for i in range(1,14):
  v*=Fraction(5-2*i,2*i)
  if 9<=i<=12:assert v.numerator%13==0 and v.numerator%169
  if i==13:assert v.numerator%13
 # Linear response of the square root to p and q at (1+y)^3.
 C=(1+x)**8
 assert all(not cf(C*x**j,11) for j in [1,2])
 assert [[cf(C*x**j,k)for j in [1,2]]for k in [9,10]]==[[1,8],[0,1]]
 print("cubic direction, 11th binomial has valuation one")

if __name__=='__main__':
 first()
 directions()
 cube()

