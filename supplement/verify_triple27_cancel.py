"""Critical case where the transverse moment cancels: x^24 coefficient = 3*13."""
from flint import nmod_poly
from math import comb
if not __debug__:raise RuntimeError("enable assertions")
x=nmod_poly([0,1],13)
def c(k):return (-1)**(k-1)*pow(k,-1,13)
K=[(c(5)-3*comb(12,8))*7%13,(c(4)-3*comb(12,7))*7%13,(3*c(2)-3*comb(12,5))*10%13]
X=[7,6,6];V=[10,10,11]
assert K==[9,3,2] and [(a+b)%13 for a,b in zip(K,V)]==[6,0,0]
assert -6*pow(512,-1,13)%13==4
assert (2**9*8)%13
# A+=1, A-=x, B+^2=-f/g. The g=0 cases are included by cross multiplication.
g=2*(x*x-1); f=x*x*(1-x**3)
R=x**3*(1-x*x)*g+3*(x**3-1)*f
for k,beta,d in ((7,7,6),(4,5,3)):
 assert 4*k*pow(beta,-4,13)%13==d
 p=8*(1-x**5)-d*(1-x)**5
 assert p.gcd(R)==x-1 and p.gcd(x**2+x+1)==1
 print("critical ratio",k,d,p.gcd(R),p.gcd(x**2+x+1))

