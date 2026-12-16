"""Even quartic infinity chart: differences, small and unit last-gate parameters."""
from verify_tail182 import six
from verify_even27 import tail,mod,red,val
from verify_even27_zero_b import regular
from frob_square import determinant
if not __debug__:raise RuntimeError("enable assertions")

def ranks():
 for t in [(11,13),(11,0),(11,19),(0,19)]:
  cols=(3,5,7,9,*t)
  v,u,d=six((1,0,0),cols)
  assert v[-1] and u[6] and ((3*u[1]-u[0])%13 or (3*u[4]-u[3])%13)
  print("six columns",cols,"OK")


def tails():
 for a in (10,11,12):
  h,z,C=regular(a)
  assert all(row[0].subs({'h':0,'z':1})for row in C[:3])
  assert C[0][0].gcd(C[0][1])==1
  # Position with H+Z=0 is covered by a separate chart.
  if a==12:
   assert C[1][0]==2*z**2*(h+z)
   assert C[2][0]==4*z**2*(h+z)**3
  T,R=tail(a)
  for j in range(7,30):
   for i in (0,2,4,6):
    f=R[j,i]
    if i==6 and j!=19:assert not mod(f)
    if i!=6 and j%2==0:
     g=mod(f)-(h**26 if j==i+26 else 0)
     assert all(m[1]>=2 for m in g.monoms())
 print("tail checks OK")


def symmetric():
 T,R=tail(12)
 H,Z=T.gens()
 def r(j,i):return R[j,i].subs({'z':1})
 h,z=mod(H).context().gens()
 x=h+7
 P=[]
 for j in [9,11,13,15,17,21,23,25,27,29]:
  F=[]
  for i in (6,4,2,0):
   if j<=17:
    f=r(j,i)-H**(j-7)*r(7,i)
    if j==i+13:f+=2*(H+Z**0/2)**13
   else:
    f=r(7,4)*r(j,i)-r(j,4)*r(7,i)
   if i==6:assert all(val(v)>=1 for v in f.coeffs())
   if j<=17:assert all(val(v)>=1 for v in f.coeffs())
   F.append(f)
  A,B,C,D=F
  for k,f in enumerate((A*(H+1)**4-2*B*(H+1)**2+C,2*A*(H+1)**6-3*B*(H+1)**4+D)):
   g=mod(f,13)
   assert not g%x**4
   if j in [9,11] and not k:P.append([int(mod(A,13)(6,1)),int((g//x**4)(6,1))])
 assert P==[[2,3],[11,8]]
 print("near reflection",P,"det",determinant(P)%13)


if __name__=="__main__":
 ranks()
 tails()
 symmetric()

