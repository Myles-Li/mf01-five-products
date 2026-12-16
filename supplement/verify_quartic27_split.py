"""Six inner equations at the separated-endpoint chart of the quartic scale."""
import argparse
from math import comb
from verify_square27_unit import coeff
from even_tail13 import red
from frob13 import nmod_mpoly_ctx,image_input
from verify_triple_d13 import roots
from image_actions import data
from frob_square import product_poly

if not __debug__:raise RuntimeError('enable assertions')

def quartic(a):
 T=nmod_mpoly_ctx.get(('z','a','b','c','d'),13)
 z,u,b,c,d=T.gens();o=z*0;I=z**0
 A=[d,c,b,u,I]
 f=[coeff(a,i) for i in range(5)]
 P=[sum([v*z**(26+i-j)*red(f[i][j])for i,v in enumerate(A)if j<=26+i],o)for j in range(31)]
 h=roots(P[::-1][:16])[0][::-1]
 F=[sum(h[i]*h[j-i]for i in range(j+1))-P[j]for j in range(14,8,-1)]
 diff=sum(v*red(f[i](1)) *z**i for i,v in enumerate(A))
 p=b-3*u*u/8
 return T,F,diff,p
wt=(1,1,2,3,4)

def cubic(a):
 T=nmod_mpoly_ctx.get(('z','u','v','w'),13)
 z,u,v,w=T.gens();I=z**0;o=z*0
 P=product_poly([I,u,v,w],[comb(27-a,j)*(-z)**j for j in range(28-a)])+[o]*a
 h=roots(P[:16])[0]
 F=[sum(h[i]*h[j-i]for i in range(j-15,16))-P[j]for j in range(16,22)]
 s=z*(1-a%2)
 e=s**3+u*s*s+v*s+w
 d=(u+s)**2-4*(v+s*u+s*s)
 return F,z,e,d
wc=(1,1,2,3)
def split(a,c):
 F,z,e,d=cubic(a);_,u,v,w=z.context().gens()
 H=[f.compose(z**0,u,v,c*(-u-v-1))for f in F]
 h=H[0]
 for f in H[1:]:h=h.gcd(f)
 g=0*z
 for i,x in enumerate(H):
  for y in H[:i]:
   if x and y:g=g.gcd((x//h).resultant(y//h,2))
 return H,h,g

def check_seed(name,F,z,P,w,exponent,rebuild):
 if rebuild:image_input(F,P,w,exponent,name)
 p,n,k,V,raw=data(name)
 assert p==13 and n==len(w) and max(V)==exponent
 assert k==sum(i*j for i,j in zip(P.monoms()[0],w))
 # No dehomogenization or Hilbert extrapolation: the input itself maps to 0.
 assert raw[(exponent-k,)+(0,)*(n-1)]=={}


def check(a,rebuild=True):
 T,F,g,p=quartic(a);z=T.gens()[0]
 check_seed("quart27end"+str(a),F,z,z**(30 if a==11 else 29)*g**3,wt,
            42 if a==11 else 41,rebuild)
 F,z,e,d=cubic(a)
 _,u,v,w=z.context().gens()
 check_seed("quart27cub"+str(a),F,z,z**16*e**13*w**6,wc,73,rebuild)
 for c in ([0] if a==11 else [0,1]):
  H,h,g=split(a,c)
  expected=(u*u-2*u-4*v-3) if c else {10:z**0,11:u*u-4*v,12:(u*u-4*v)*(u+1)**13}[a]
  assert h==expected
  assert g and not ((u*(u+1)*(u+2)*(u+3))**100)%g
  for r in (0,-1,-2,-3):
   k=0*z
   for f in H:k=k.gcd((f//h).subs({'u':r}))
   # Each root not already on the curve is an endpoint allocation cubic.
   poles=0*z+1
   for j in range(4):
    if -j==r:poles*=v-j*(j-1)//2
   assert k and not poles**12%k
   for j in range(4):
    if -j==r and not k(0,0,j*(j-1)//2,0):
     U,V=-j,j*(j-1)//2
     W=c*(-1-U-V)
     sigma=1-a%2
     square=not e(1,U,V,W) and not d(1,U,V,W)
     cross=(U,V,W)==(-(a-10),(a-10)*(a-11)//2,0)
     assert square or cross
  print("split",a,c,h.factor(),g.factor())


if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--cache",action="store_true")
 option=parser.parse_args()
 for a in (10,11,12):
  check(a,not option.cache)

