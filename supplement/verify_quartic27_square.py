"""Separated quartic scale: square loci and collisions with either endpoint."""
from frob_square import nmod_mpoly_ctx, determinant
from itertools import combinations
from fractions import Fraction
from flint import nmod_mat
if not __debug__:raise RuntimeError("enable assertions")
T=nmod_mpoly_ctx.get(('x','c'),13);x,c=T.gens();I=x**0;o=0*x
def rank(B):
 g=o
 for rows in combinations(range(len(B[0])),len(B)):
  g=g.gcd(determinant([[f[i]for i in rows]for f in B]))
 return g
def col(f):return [sum([c**j*int(d)for (k,j),d in f.to_dict().items() if k==i],o) for i in range(14,8,-1)]
def setup(a):
 k=(a+1)//2;m=14-k;s=1-a%2
 A=x**k*(x-1)**m
 B=A*(x-c)
 return k,m,s,A,B

def independent(B,src):
 M=nmod_mat([[int(f(0,0))for f in col(g%B)] for g in src],13).transpose()
 assert M.rank()==len(src)
 return M


def cases():
 G=(x-1)**26-1
 for a in (10,11,12):
  k,m,s,A,B=setup(a)
  v=[m+1,13] if s else [k+1]
  src=[G,A]+[B**2//(x-s)**j for j in v]
  assert rank([col(f%B)for f in src])==(c-s)**2
  B=A*(x-s)
  q=(m if s else k)+1
  ids=sorted(set([q+1,q+2,q+3,13]))
  independent(B,[G]+[B**2//(x-s)**i for i in ids])
  h=1-s
  B=A*(x-h)
  t=(k if s else m)+1
  ids=[t+1,t+2]+([13]if 2*t>=13 else [])
  src=[G]+[B**2//(x-s)**i for i in v]+[B**2//(x-h)**i for i in ids]
  if a!=12:
   independent(B,src)
  else:
   assert not any(col((src[2]-src[-1])%B))
   independent(B,src[:-1])
   J=independent(B,[G]+[B**2//(x-s)**i for s,i in [(0,8),(0,13),(0,9),(1,9)]])
   print('last five columns',J)
 print('square ranks checked')


def special():
 # h8,h9 at the even endpoint of (12,15).
 u,v=x,c
 h=[I]
 for i in range(1,14):
  h.append(((u if i==1 else v if i==2 else o)-sum(h[k]*h[i-k]for k in range(1,i)))/2)
 d=u**2-4*v
 assert h[8]==7*v*d*(u**4+6*u*u*v+2*v*v)
 assert h[9]==8*u*v**2*d*(u**2+2*v)
 assert (h[8]//d).gcd(h[9]//d)==v
 assert h[13].subs({'c':0})==6*u**13
 assert all(not f%d for f in h[2:])
 C=Fraction(1)
 for i in range(1,14):
  C*=Fraction(3-2*i,2*i)
  if 8<=i<=12:assert C.numerator%13==0 and C.numerator%169
  if i in [7,13]:assert C.numerator%13
 assert (120-3*16**2//8)%13==11
 print("two simultaneous thirteenth powers and the ninth coefficient checked")


if __name__=='__main__':
 cases()
 special()

