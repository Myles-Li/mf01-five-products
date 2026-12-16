"""Two-equation chart for the nonzero normalized last-gate parameter."""
from flint import fmpq_mpoly_ctx
from itertools import product
if not __debug__:raise RuntimeError("enable assertions")
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def symbolic():
 T=fmpq_mpoly_ctx.get(('j','k','l','a','b','r','v','w','d','e','h'))
 j,k,l,a,b,r,v,w,d,e,h=T.gens()
 J=[j,k,l];E=[d,e,h];Q=[2*r*a,2*r*b,v];A=[a,b]
 x=cross(J,E);u=cross(J,A);y=cross(E,A)
 D=x*v+cross(E,Q)*l-cross(J,Q)*h
 assert cross(J,Q)==2*r*u and cross(E,Q)==2*r*y
 assert x*Q[0]==-2*r*y*j+2*r*u*d
 assert x*Q[1]==-2*r*y*k+2*r*u*e
 assert x*Q[2]==-2*r*y*l+2*r*u*h+D
 assert cross(J,Q)**2-4*x*cross(E,Q)==-4*r*(2*y*x-r*u**2)
 # Substitute w=r*u/(2*x) without division.
 for i in range(3):
  test=r**2*u**2*J[i]-2*x*r*u*E[i]+x*x*Q[i]
  assert test==-r*J[i]*(2*x*y-r*u**2)+(x*D if i==2 else 0)
 # If H=E_i Q3-E3 Q_i, T=J_i E3-J3 E_i and K=J_i Q3-J3 Q_i,
 # evaluate the i-th equation at 4*w*T=K.
 for i in (0,1):
  H=E[i]*v-h*Q[i];K=J[i]*v-l*Q[i];U=J[i]*h-l*E[i]
  assert J[i]*K*K-4*E[i]*K*U+4*Q[i]*U*U==J[i]*(K*K-4*U*H)
 print("identities over Q verified")
def canonical():
 # J=(1,0,0), E=(a,b,c), Q=(x,y,z). For b != 0, second row
 # fixes w; otherwise y=0 is needed.  In the rank-one case no split
 # over F13 is required: a quadratic always splits over its algebraic closure.
 p=13
 count=0
 for a,b,c,x,y,z in product((0,1,2,4,7,12),repeat=6):
  if not (x or y or z):continue
  if b:
   ok=(b*z-c*y)%p==0 and (y*y-4*b*(a*y-b*x))%p==0
  else:
   ok=y==0 and (z*z-4*c*(a*z-c*x))%p==0
  # independent common-root check via the remainder of the quadratic
  # modulo an available nonconstant linear equation.
  if b or c:
   m,n=(b,y) if b else (c,z)
   u=n*pow(4*m,-1,p)%p
   direct=u!=0 and (4*u*u-4*u*a+x)%p==0 and (4*u*b-y)%p==0 and (4*u*c-z)%p==0
  else:direct=y==z==0
  assert ok==direct
  count+=1
 print("selected canonical rows over F13:",count)
if __name__=='__main__':
 symbolic()
 canonical()
