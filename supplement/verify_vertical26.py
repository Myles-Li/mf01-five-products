"""Vertical line F9. Necessary conditions for three distinct completions."""
from lastgate import inputs,forms
from flint import ctx
ctx.threads=1
if not __debug__:raise RuntimeError("assertions required")
def coef(f,i):
 return f.context().from_dict({(*m[:-1],0):c for m,c in f.to_dict().items() if m[-1]==i})
def check(a):
 R,_,P=inputs(a,26-a)
 h,b,c,d,e,s,t=R.gens()
 F=forms(P)[0]
 for var,k,i,lc in [(b,9,1,3),(c,17,2,-3),(d,18,2,-3),(e,19,2,-3)]:
  assert F[k].degrees()[-1]<=i
  Q=coef(F[k],i)
  assert Q.derivative(str(var))==R.constant(lc)/8
  X=list(R.gens())
  X[X.index(var)]-=8*Q/lc
  F={j:y.compose(*X) for j,y in F.items() if j<=19}
  assert not coef(F[k],i)
 f=F[9]
 assert f.degrees()[-1]==0
 g=f.derivative('p6')
 assert g==(3*h/184 if a==13 else 13*(11*h+32)/8832)
 C=[coef(F[j],i)for j in (17,18,19)for i in (0,1)]
 assert all(not any(y.degrees()[1:5]) for y in [f]+C)
 G=None
 for x in C:
  q=f.resultant(x,'p6')
  G=q if G is None else G.gcd(q)
 assert G==(h if a==13 else R.constant(1))
 print(a,'coefficient',g,'resultant gcd',G)
if __name__=='__main__':
 check(13);check(12)
