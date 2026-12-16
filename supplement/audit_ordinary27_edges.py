"""Verify the projection formulas as polynomial identities over Q."""
from flint import fmpq_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')
def audit():
 T=fmpq_mpoly_ctx.get(('x','c','r','s','t','a','b','d','e','f','g','h'))
 x,c,r,s,t,a,b,d,e,f,g,h=T.gens()
 B=x**8+2*c*x**7+a*x**6+b*x**5+d*x**4+e*x**3+f*x**2+g*x+h
 L=r*(x**4+c*x**3)+s*x**2+t*x
 Y=L**2-r**2*B
 def cf(i):return (Y//x**i)%x
 assert not Y//x**7
 q1,q2,q3=cf(6),cf(5),cf(3)-c*cf(4)
 p=(a-c**2)/2
 u=(b-2*c*p)/2
 assert q1==2*r*(s-r*p)
 assert q2==2*r*(t-r*u+c*(s-r*p))
 assert q3==2*s*t-c*s*s-2*r*c*c*t-(e-c*d)*r**2
 ob=2*p*u-c*p*p-2*c*c*u-(e-c*d)
 assert q3-r**2*ob==(s-r*p)*(2*t-c*(s+r*p))+(t-r*u)*2*r*(p-c*c)
 assert (t-r*u+c*(s-r*p))*q1==(s-r*p)*q2
 assert q3-s*(2*t-c*s)==-2*r*c*c*t-(e-c*d)*r*r
 assert t+c*s-3*c*s/2==(2*t-c*s)/2
 # Cancel the common factor in the first two equations before specialization.
 A=s-r*p
 D=t-r*u+c*A
 assert D*q1-A*q2==0
 assert (D-3*c*A/2)-(2*t-c*s)/2==r*(c*p/2-u)
 print('Projection, quartic obstruction, quadratic relation, syzygy OK over Q')
if __name__=='__main__':audit()
