"""Two endpoint deformations in the balanced contact family, with D(1)D(-1) nonzero."""
from frob_square import *
from cross_smooth13 import poly_gcd
if not __debug__:raise RuntimeError('enable assertions')
T=nmod_mpoly_ctx.get(('a','b'),13);a,b=T.gens();o=0*a;I=o+1
F,j,E,S,M,proj,last=quad_obst(a,b,-I,I,'direct')
f=F//a
assert F==a*f
def polar(root,k):
 P=product_poly(S,S)
 for _ in range(k):
  Q=[o]*(len(P)-1)
  for i in range(len(Q)-1,-1,-1):Q[i]=P[i+1]+(Q[i+1]*root if i+1<len(Q)else o)
  assert not P[0]+root*Q[0]
  P=Q
 return P
X=[-I]+[o]*25+[I]
P=[X,[o]+X,[o]*13+[I],[o]*13+M,polar(1,8),polar(-1,8)]
K,L,G=zip(*(proj(W)for W in P))
N=[list(v)for v in zip(*K)]
v=[(-1)**i*determinant([r[:i]+r[i+1:]for r in N])for i in range(6)]
R=((1+a+b)*(1-a+b))
g=v[0]
for x in v:g=g.gcd(x)
assert g==-R
v=[x//g for x in v]
def dot(V):return [sum(x*y[i]for x,y in zip(v,V))for i in range(len(V[0]))]
l=dot(L);e=dot(G);q=last(l)
A,B=parallel(E,j);D,H=parallel(E,e);U,V=parallel(E,q)
det=(A*V-B*U)**2-4*(A*H-B*D)*(D*V-H*U)
def rs(x):return f.resultant(x,1)
assert rs(A).gcd(rs(B))==a**24
assert det

d0=determinant([j,e,q]);d1=v[3]*determinant([j,E,q])
def reduce(y):
 return y.compose(b,a).__mod__(f.compose(b,a)).compose(b,a)
def power(y,k):
 x=I
 for _ in range(k):x=reduce(x*y)
 return x
w=reduce( power(reduce(d0+d1),8)*power(reduce(v[4]),13)-power(reduce(d0-d1),8)*power(reduce(v[5]),13))
G=rs(det)
assert G
m1=a*a+5*a+1;m2=a*a+8*a+1
for f1 in (v[3],v[4],v[5],v[4]-v[5],w):
    d=G.gcd(rs(f1))
    assert not (a**260*m1**28*m2**28)%d
    print('common factors',d.factor())
T2=nmod_mpoly_ctx.get(('a','b','q'),13)
def lift(u):return T2.from_dict({(m[0],m[1],0):c for m,c in u.to_dict().items()})
for m in (m1,m2):
    assert m.factor()[1]==[(m,1)]
    h=poly_gcd(lift(f%m),lift(det%m),lift(m))
    v=poly_gcd(h,lift(R%m),lift(m))
    assert h.degrees()[1]==v.degrees()[1]==1
    print(m,'only D(1)D(-1) = 0')
