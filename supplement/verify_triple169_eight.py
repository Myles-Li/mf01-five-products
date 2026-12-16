"""Independent order 8 check at the exceptional pair of triple roots.
No use of the other scripts, or of an assumed ratio of endpoint scales.
Work over the whole algebraic closure via polynomial identities.
"""
from flint import nmod_mpoly_ctx,nmod_poly,ctx
if not __debug__:raise RuntimeError("keep assertions")
ctx.threads=1
T=nmod_mpoly_ctx.get(('a','b','c','d'),13)
a,b,c,d=T.gens()
O=T.constant(0);I=O+1
wt=(2,3,2,3)
def weight(v):return sum(x*y for x,y in zip(v,wt))
def cut(g,n=8):
 return T.from_dict({m:r for m,r in g.to_dict().items()if weight(m)<=n})
def part(g,n):return cut(g,n)-cut(g,n-1)
def at_least(g,n):return not cut(g,n-1)
def prod(A,B):
 C=[O]*(len(A)+len(B)-1)
 for i,x in enumerate(A):
  for j,y in enumerate(B):C[i+j]=cut(C[i+j]+x*y)
 return C
def root(A,n):
 x=[I]
 for j in range(1,n+1):
  x.append(cut(A[j]-sum((x[k]*x[j-k]for k in range(1,j)),O))/2)
 return x
def calc():
 # Descending order. Lost constant in P has no effect.
 p=prod([I,-3*I,3+a,-1-a+b],[I,3*I,3+c,1+c-d])+[O]*26
 S=root(p,16);B=root(S,8)
 assert not B[1]
 J=[y-x for x,y in zip(S,prod(B,B))]
 G=[y-x for x,y in zip(p,prod(S,S))]
 assert not any(G[:26]) and G[26]==-I
 # Long division is trivial to order 8, G has degree at most six.
 F=J[9]
 u=cut(J[11]+J[10]*G[27]-10*F)
 r=cut(J[13]+2*J[11]+J[10]*(G[29]+2*G[27])-10*F)
 assert at_least(J[10],5) and at_least(F,5) and at_least(u,6) and at_least(r,7)
 assert part(F,5)==6*(a*b-c*d)
 assert part(F,6)==part(u,6)==3*(a**3+2*b*b-c**3-2*d*d)
 assert part(r,7)==-(a+c)*(a*b-c*d)
 print('R8',part(r,8))
 A=c**3*(d*d+d+1)-2*(d+1)
 B0=c**3*(d*d+d)+3*(d*d+d+1)
 C=c**3*(d**3-3*d**2-3*d+1)+8*d*d-2*d+8
 assert part(r,8).compose(c*d,I,c,d)==c*(d-1)*C
 assert part(F,6).compose(c*d,I,c,d)==3*(d-1)*A
 D=b*(a**3-3*b*b)-d*(c**3-3*d*d)
 assert D.compose(c*d,I,c,d)==(d-1)*B0
 def eliminate(m,n):
  def split(g):
   f=g.subs({'c':0})
   p=(g-f)//c**3
   assert f+c**3*p==g
   return p,f
  x,y=split(m);q,p=split(n)
  h=x*p-q*y
  assert all(not any(l[:3])for l in h.monoms())
  t=nmod_poly([0,1],13)
  return sum((int(k)*t**m[-1]for m,k in h.to_dict().items()),t*0)
 f=eliminate(A,B0);g=eliminate(A,C)
 assert f.gcd(g)==nmod_poly([1],13)
 print('minors',f,g,'gcd',f.gcd(g))
if __name__=='__main__':calc()
