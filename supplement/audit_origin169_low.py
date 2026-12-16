"""Independent small-scale even test. Standard powers of X, no use of lastgate.
Work in F_13[z][X] and differentiate the polynomial divisions.
"""
from flint import nmod_mpoly_ctx,ctx
from itertools import combinations
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
X,z=nmod_mpoly_ctx.get(('X','z'),13).gens()
one=X**0
def coeff(f,k):
 return X.context().from_dict({(0,j):c for (i,j),c in f.to_dict().items()if i==k})
def root(f,n):
 r=X**n
 for k in range(n-1,-1,-1):
  r+=coeff(f-r*r,n+k)*X**k/2
 assert all(i<n for i,j in (r*r-f).monoms())
 return r
def minor(u,v,w):
 return sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3])for i in range(3))
def tests(b,d,f):
 m=X**6+b*X**4+d*X**2+f
 p=m*X**26
 S=root(p,16);B=root(S,8)
 G=S*S-p;J=B*B-S
 # restrict to the three high rows already set to zero before forming L
 H=G%X**13
 L=H//B
 rows=[]
 for n,dp in enumerate((X**29,X**27,X**13*m)):
  ds=(dp//S)/2
  db=(ds//B)/2
  dg=ds*S*2-dp;dj=2*B*db-ds
  dL=((dg%X**13)-db*L)//B
  de=(dg%X**13)-db*L-B*dL
  # B7=0 throughout, so the quotient constant has no effect on E7.
  rows.append([coeff(dj,7),coeff(dg,15),coeff(dL,3),coeff(dj,5),
    coeff(dj,3)-(coeff(J,6)if n==0 else 0),
    2*coeff(dL,1)-coeff(db,5)*coeff(L,4),coeff(de,7)])
 return coeff(G,14),list(map(list,zip(*rows)))
def rank(b,d,f,out):
 h,A=tests(b,d,f)
 for ix,more in enumerate(((3,4),(5,))):
  g=h
  for i,j,k in combinations((0,1,2)+more,3):g=g.gcd(minor(A[i],A[j],A[k]))
  assert g==out[ix],(h,g,out[ix])
def main():
 # Nonzero d can be made 1; the last b=d=0 chart has f a unit.
 rank(0,1,z,(1,1));rank(0,0,1,(1,1))
 rank(1,z,-(1+2*z)/7,((z+4)**3,(z+3)*(z+4)**5))
 rank(1,2*z-3*z*z,z*z*(1-2*z),((z+4)**6,(z+2)*(z+6)**2*(z+4)**9))
 for f in (0,7,10):
  _,a=tests(1,10,f)
  det=a[0][0]*a[1][1]-a[1][0]*a[0][1]
  assert bool(det)==(f!=10)
  assert not a[0][2] and not a[1][2] and not a[2][2] and not a[5][2]
  if f:assert a[0][0]*a[2][1]-a[2][0]*a[0][1]
  assert a[6][2]=={0:0,7:2,10:7}[f]
 h,a=tests(1,10+z,z/2)
 assert not h%(z*z) and a[2][2]==8*z*z
 assert all(not q%(z*z)for q in a[2]+a[6])
 print('even: four rank charts and low-order derivatives checked')
 Y=X*X-1
 for w,a,c,y in ((3,4,3,1),(9,1,10,4)):
  assert (a-c+7*(1-w))%13==(a-w*c-12*(1-w*w))%13==0
  M=((X-1)**3+z*(a*(X-1)+1))*((X+1)**3+z*(c*(X+1)-w))
  P=Y**13*M
  S=root(P,16);G=S*S-P
  assert (coeff(G,11)-12*coeff(G,15)/8)%z**5==y*z**4
 print('two final fourth-order coefficients checked using Y^13 M')
if __name__=='__main__':main()
