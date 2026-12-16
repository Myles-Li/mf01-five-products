"""Finite endpoint chart, square reductions for (10,17),(11,16),(12,15)."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx,nmod_mat
from math import comb
from frob_square import determinant,quad_lambda
from itertools import combinations
T=nmod_mpoly_ctx.get(('x','a','b'),13);x,a,b=T.gens();I=x**0;o=x*0
def cf(f,j):
 return sum((int(d)*a**k*b**l for (i,k,l),d in f.to_dict().items()if i==j),o)
def chunk(f):
 A=[o for _ in range(17)]
 for (i,k,l),d in f.to_dict().items():A[i]+=int(d)*a**k*b**l
 return A
def root(f):
 S=chunk(f)
 B=[I]
 for i in range(1,9):B.append((S[16-i]-sum(B[t]*B[i-t] for t in range(1,i)))/2)
 J=[sum(B[t]*B[i-t]for t in range(i-8,9))-S[16-i]for i in range(9,14)]
 return B,J[0],[J[1],J[2],J[4]-B[1]/2*J[3]]
def base(k):
 A=x**k*(x-1)**(14-k);S=A*(x*x+a*x+b)
 return (A,S,*root(S))

def projected(S,B):
 c=B[1]/2
 def mul(A,D,k):return sum((A[i]*D[k-i]for i in range(max(0,k-len(D)+1),min(k+1,len(A)))),o)
 def pi(f):return [f[2]-f[0]*B[2],f[3]-f[0]*B[3],f[5]-f[0]*B[5]-c*(f[4]-f[0]*B[4])]
 def proj(p):
  f=chunk(p%S)[::-1]
  L=[]
  for i in range(4):L.append(f[4+i]-mul(B,L,i))
  E=[f[8+j]-mul(B,L,4+j)for j in range(6)]
  return f[1:4]+[L[1]-c*L[0],E[1]-B[1]*E[0]],L,pi(E)
 def last(L):return pi([mul(L,L,j)for j in range(6)])
 return proj,last
def cols(aa,src=None):
 k=(aa+1)//2
 A,S,B,F,j=base(k);s=1-aa%2
 if src is None:
  src=[(x-1)**26-1,A,x*A]+[S*S//(x-s)**i for i in ([10,13] if aa==10 else [7] if aa==11 else [9,13])]
 p,last=projected(S,B)
 G,L,E=zip(*(p(f)for f in src))
 return F,j,list(zip(*G)),L,E,last
def rank(G):
 g=o
 for r in combinations(G,len(G[0])):
  g=g.gcd(determinant(r))
 return g

def kernel(j,G,L,E,last):
 for z in quad_lambda(G):
  l=[sum(t*f for t,f in zip(z,r))for r in zip(*L)]
  e=[sum(t*f for t,f in zip(z,r))for r in zip(*E)]
  yield determinant([j,e,last(l)])

def double(f):return f.compose(x,-2*a,a*a)

def endpoint(aa,ms,mt):
 k=(aa+1)//2;m=14-k;s=1-aa%2;t=1-s
 r=2-ms-mt
 v=(m if s else k)+ms;u=(k if s else m)+mt
 A=(x-s)**v*(x-t)**u;S=A*(x-a)**r
 B,F,j=root(S)
 def ids(q,d):
  if d==0:return []
  return sorted(set(list(range(q+1,q+d+1))+([13]if q<13<=2*q else [])))
 left=ids(v,1+2*ms);right=ids(u,2*mt)
 src=[(x-1)**26-1]+[A*x**i for i in range(r)]+[S**2//(x-e)**i for e,I in [(s,left),(t,right)]for i in I]
 p,last=projected(S,B)
 G,L,E=zip(*(p(f)for f in src))
 return (left,right),F,j,list(zip(*G)),L,E,last

def generic():
 for aa in (10,11,12):
  F,j,G,L,E,last=cols(aa)
  d=rank(G)
  if aa==11:
   assert d==b*b
   continue
  if aa==12:
   assert not F%(a*a-4*b)
   F=F//(a*a-4*b)
  p=(a+b+1)**2
  assert not d%p
  h=d//p;g=F.resultant(h,2)
  for v in kernel(j,G,L,E,last):
   assert not v%p
   if v:g=g.gcd(h.resultant(v//p,2))
  print("generic",aa,g.factor())
  for c in ([-5] if aa==10 else [-2,-3]):
   k=F.subs({'a':c}).gcd(h.subs({'a':c}))
   if aa==10: assert k==1
   else: assert not ((a*a-4*b).subs({'a':c})**5)%k
  bound=(a+5)if aa==10 else (a+2)**10*(a+3)**2
  assert g and not bound%g


def fourth():
 F,j,G,L,E,last=cols(12)
 assert not double(F) and all(not double(f)for f in j)
 A=x**3*(x-1)**4*(x-a)
 B=[cf(A,i) for i in range(8,-1,-1)]
 V=chunk(A//(x-1)-A//(x-a))
 J=[V[6],V[5],V[3]-B[1]/2*V[4]]
 h=double(rank(G))
 assert h
 rank4=h
 for z in quad_lambda(G):
  z=list(map(double,z))
  rank4=rank4.gcd(z[3])
  l=[sum(t*double(f)for t,f in zip(z,r))for r in zip(*L)]
  e=[sum(t*double(f)for t,f in zip(z,r))for r in zip(*E)]
  def pi(f):return [f[2]-f[0]*B[2],f[3]-f[0]*B[3],f[5]-f[0]*B[5]-B[1]/2*(f[4]-f[0]*B[4])]
  y=pi([sum((l[i]*l[u-i]for i in range(max(0,u-3),min(4,u+1))),o)for u in range(6)])
  h=h.gcd(determinant([J,e,y]))
 assert rank4==1 and h==(a-1)**5
 print("fourth root at a nonendpoint",h.factor())


def kernel6(G,L,E,last):
 v=[(-1)**i*determinant([r[:i]+r[i+1:]for r in G])for i in range(6)]
 l=[sum(t*f for t,f in zip(v,r))for r in zip(*L)]
 e=[sum(t*f for t,f in zip(v,r))for r in zip(*E)]
 return v,l,e,last(l)


def strip(F):
 for f in [a,a-1]:
  while F and not F%f:F=F//f
 return F


def one_end():
 for aa in (10,11,12):
  for ms in (1,0):
   ids,F,j,G,L,E,last=endpoint(aa,ms,1-ms)
   f=strip(F)
   assert f
   if len(G[0])==5:
    assert determinant(G).gcd(f)==1
   elif len(G[0])==6:
    v,l,e,q=kernel6(G,L,E,last)
    assert determinant([j,e,q]).gcd(f)==1
   else:
    assert (aa,ms)==(12,0) and ids==([9,13],[8,9,13])
    h=a*a+9*a+10
    assert not h**2%f and not f%h
    assert all(r[-1]==r[3]for r in G) and L[-1]==L[3]
    p=[u-v for u,v in zip(E[-1],E[3])]
    v,l,e,q=kernel6([r[:-1]for r in G],L[:-1],E[:-1],last)
    def wedge(X,Y):return determinant([p,X,Y])%h
    d=wedge(j,q)
    assert d==9*a+10 and d.gcd(h)==1
    assert (d*d-4*wedge(j,e)*wedge(e,q))%h==a+4
    assert (a+4).gcd(h)==1 and all(w.gcd(h)==1 for w in v)
   print("one endpoint",aa,ms,ids,f.factor())
  for ms in range(3):
   ids,F,j,G,L,E,last=endpoint(aa,ms,2-ms)
   assert bool(F)==(ms!=1 if aa==10 else ms==1)
   if not F:assert not any(j)


if __name__=="__main__":
 generic()
 fourth()
 one_end()

