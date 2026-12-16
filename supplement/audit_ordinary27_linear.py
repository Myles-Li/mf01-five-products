"""Check the low coefficient identities in ORDINARY27_LINEAR independently."""
from math import comb
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')
def check(k):
 T=nmod_mpoly_ctx.get(('y','t','z','g','u','v')+tuple('h%d'%i for i in range(1,17)),13)
 y,t,z,g,u,v,*hh=T.gens()
 h=[z**0]+hh
 H=sum(y**i*c for i,c in enumerate(h[:7]))
 W=H**2
 b=h[1]/2
 d=(h[2]-b*b)/2
 p=(d-b*b)*u+b*v
 gamma=g*z**13
 R=y**4*(u+v*y+p*y**2)
 N=6*W-y*W.derivative(0)
 rhs=N*(gamma-R)-W*y*R.derivative(0)
 # Coefficients in gamma*f obtained by direct polynomial division by H.
 coef=[]
 for i in range(7):
  val=rhs%y
  coef.append(val)
  rhs=(rhs-H*val)//y
  assert val==2*(3-i)*gamma*h[i]+sum((7+2*i-3*j)*q*h[i-j] for j,q in enumerate((u,v,p),4)if j<=i)
 # Compare the two sides of the short Taylor system coefficient by coefficient.
 F=sum(coef[j]*(z*(1+t))**(3+k-j)for j in range(4+k))
 D=2*g*(z*(1+t))**(1+k)*sum((16-j)*h[j]*(z*(1+t))**(15-j)for j in range(16))
 lhs=(F-D)%t**k
 for i in range(k):
  m=sum((coef[j]-2*(3-j)*gamma*h[j])*comb(15-j,i)*z**(3+k-j) for j in range(1,4+k))
  K=2*sum((3-j)*h[j]*comb(15-j,i)*z**(15-j)for j in range(4+k,16))
  lhs-=(m-g*z**(1+k)*K)*t**i*(1+t)**(1+k)
 assert not lhs%t**k
 assert not (coef[3+k]+2*k*gamma*h[3+k]-sum((7+2*(3+k)-3*j)*q*h[3+k-j]for j,q in enumerate((u,v,p),4)if j<=3+k))
 print('reversal, two columns, Taylor rows and constant term',k,'OK')
if __name__=='__main__':
 for k in (1,2,3):check(k)

