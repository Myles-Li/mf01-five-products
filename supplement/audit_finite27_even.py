"""Independent integer checks: no binomial-coefficient formula for the shifted factor."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import fmpz_mpoly_ctx
R=fmpz_mpoly_ctx.get(('y','s','delta','d'))
y,s,t,d=R.gens();a=s+1;b=s-1
def cf(f,k):
 return sum((int(v)*s**j*t**m*d**n for (i,j,m,n),v in f.to_dict().items()if i==k),y*0)
A=((y-s)**2-1)**13
Q=A*y**2*(y*y-a*a)**2
for i,z in zip((7,9,11),(9,11,0)):
 H=cf(Q,i)*b**(i+1)
 assert all(int(c)%13==0 for c in H.coeffs())
 assert all(int(c)%169==0 for (_,j,_,_),c in (H-13*(11*s**3+z*s**4)).to_dict().items()if j<5)
 assert all(int(c)%13==0 for c in (cf(A//(y-b),i)*b**(i+1)+(a*b)**13).coeffs())
# exact low terms of the square of the reference root
Z=y*y+t;D=y*y+d
S=(Z**7-s**13*y)*D
for k in (7,9,11):
 H=cf(S*S,k)
 if k==11:H+=42*s**13*t**2*d**2
 assert not H% (s**13*t**3)
assert not (cf(S*S,13)+2*s**13*t*7*d**2)%(s**13*t**2)
print('shifted endpoint numerator, pole cancellation and odd coefficients verified over the integers')
