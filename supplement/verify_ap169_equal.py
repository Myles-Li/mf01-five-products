"""Equal valuation at the first AP layer. Rebuild from the endpoint derivative and lastgate."""
from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx, fmpq_mat, ctx
from lastgate import forms
from math import comb
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
names=('x','c','d','v','b','j','f','q','r','k','t')
A=fmpq_mpoly_ctx.get(names)
B=nmod_mpoly_ctx.get(names,13)
x,c,d,v,b,j,f,q,r,k,t=A.gens()
X,C,D,V,*_=B.gens()
Z=0*x;I=1+Z
def tr(a):
 return A.from_dict({m:h for m,h in a.to_dict().items()if m[-1]<=lim})
class Jet:
 def __init__(self,a):self.a=a
 def __add__(a,b):return Jet(a.a+(b.a if isinstance(b,Jet) else b))
 __radd__=__add__
 def __neg__(a):return Jet(-a.a)
 def __sub__(a,b):return a+-b
 def __rsub__(a,b):return b+-a
 def __mul__(a,b):return Jet(tr(a.a*b.a) if isinstance(b,Jet) else a.a*b)
 __rmul__=__mul__
 def __truediv__(a,b):return Jet(a.a/b)
def calc(P,H):
 p=P[:]
 for i in range(6,-1,-1):p[i+13]+=H*p[i]
 F,L,j,e,Q=forms(list(map(Jet,map(tr,p))))
 return [F[i].a for i in (18,19,9,17,21,25)],[(a.a,b.a,c.a) for a,b,c in zip(j,e,Q)]
def row(p,k):
 return A.from_dict({m[:-1]+(0,):w for m,w in p.to_dict().items() if m[-1]==k})
def bar(p,k):
 return B.from_dict({m:int(h.p)*pow(int(h.q),-1,13) for m,h in row(p,k).to_dict().items()})
base=[I,Z,Z,Z,I]+[Z]*27
indices=(2,3,5,9,13)
def jac():
 global lim
 lim=1
 mat=[]
 for h in indices:
  p=base[:]
  if h!=13:p[h]=t
  G,_=calc(p,t if h==13 else Z)
  mat.append([row(y,1).to_dict().get((0,)*len(names),0) for y in G[:5]])
 M=fmpq_mat(mat).transpose()
 a=M.det()
 assert int(a.p)%13 and int(a.q)%13
 return M.inv()
inv=jac()
def solve(P,n):
 global lim
 P=P[:]
 p9=P[9];P[9]=Z
 H=Z
 for lim in range(1,n+1):
  F,_=calc(P,H)
  b=[row(y,lim)for y in F[:5]]
  for i,h in enumerate(indices):
   u=sum((b[m]*inv[i,m]for m in range(5)),Z)*t**lim
   if h==13:H-=u
   else:P[h]-=u
 F,R=calc(P,H)
 assert not any(F[:5])
 return P[9]-p9,H,F[5],R

def poly(G,w):
 a,b,c=G
 return 4*w*w*a-4*w*b+c
def deriv(G,w):return 8*w*G[0]-4*G[1]
roots=((fmpq(5,64),1),(fmpq(-7,64),7))
def generic():
 for n in (3,7):
  p=base[:]
  for i,l in zip(range(6,14),(c,d,b,j,f,q,r,k)):p[i]=l*t**(i-4)
  p[19]=v*t**n
  W,H,F,(G,L,E)=solve(p,9)
  assert row(W,5).subs({'v':0})==6*c*d/7-j
  assert all(not row(y,h)for y in G for h in range(6))
  assert all(not row(y,h)for y in L for h in range(7) if h!=3)
  assert all(not row(y,h)for y in E for h in range(9) if h!=5)
  if n==3:
   assert row(F,5)==3*c*v/28 and not any(row(F,h) for h in range(9) if h!=5)
   assert not any(row(H-8*F,h)for h in range(9))
   assert bar(W,5)==-D*C-B.gens()[5]+C*V
   assert [bar(y,3)for y in L]==[9*V,11*V,12*V]
   assert [bar(y,5)for y in E]==[3*C*V,6*C*V,8*C*V]
  else:
   assert not any(row(F,h)for h in range(9))
   assert not any(row(H-8*F,h)for h in range(10))
   for w,al in roots:
    assert not row(poly(G,w),6)
    assert row(poly(L,w),7)==(-v/64 if al==1 else 7*v/32)
    assert not row(poly(E,w)+2*c*t*t*poly(L,w)/7+al*F/32,9)
 print("arbitrary independent tails, valid over Q")

def source(n):
 p=base[:];p[6]=c*t**2;p[19]=v*t**n
 # normalized derivative (25)*((Y-x)^2-1)^12, followed by integration
 P=[I]
 for _ in range(12):
  Q=[Z]*(len(P)+2)
  for i,a in enumerate(P):
   Q[i]+=(x*x-1)*a;Q[i+1]-=2*x*a;Q[i+2]+=a
  P=Q
 for h in range(7,18):p[h]=25*P[31-h]*d*t**(h-4)/(32-h)
 assert bar(p[9],5)==(X*X+9)*D
 return solve(p,9 if n==3 else 13)
def small():
 W,H,F,(G,L,E)=source(3)
 assert bar(W,5)==-D*(C+X**2+9)+C*V
 def f0(z):return z.subs({'x':2,'c':0})
 A1=f0(bar(poly(G,10),6))
 A2=f0(bar(poly(E,10)-6*F/8,9))
 A3=f0(bar(H-8*F,9))
 assert A1==2*D**2+11*D*V+D+10*V**2
 assert A2==8*D**3+5*D**2+8*D*V**2+4*D*V+8*D+5*V**3
 assert A3==V*(11*D**2+7*D*V+3*D+6*V**2)
 assert A1.resultant(A2,'d').gcd(A1.resultant(A3/V,'d'))==V**2
 assert A1.subs({'v':0})==2*D*(D-6) and (A3/V).subs({'v':0,'d':6})==11
 print("m=3 lambda and intermediate m eliminated")
def large():
 W,H,F,(G,L,E)=source(7)
 def fn(y,i):
  a=list(B.gens());a[1]=-X*X-9
  return bar(y,i).compose(*a)
 def dep(y):
  a=list(B.gens());a[2]=3*X
  return y.compose(*a)
 def nov(y):return y.subs({'v':0})
 h=fn(H-8*F,13)+2*X**13
 g=fn(F,9)
 assert g==7*X**2*D+5*X**2*V+5*X*D**2+9*D**3+3*D+6*V
 assert [fn(y,6)for y in G]==[D*(D-3*X)*y for y in (12,11,10)]
 a,b,c0=[dep(fn(y,7))for y in L]
 e,f,g0=[dep(fn(y,9))for y in E]
 r=(a*g0-c0*e)**2-4*(a*f-b*e)*(b*g0-c0*f)
 assert dep(h).resultant(dep(g),'v').gcd(r.resultant(dep(g),'v'))==X
 for w,al in roots:
  comb0=poly(E,w)+2*c*t*t*poly(L,w)/7+al*F/32
  comb1=deriv(E,w)+2*c*t*t*deriv(L,w)/7
  assert not any(row(comb0,i) for i in range(13))
  test=nov(fn(comb0,13)*fn(deriv(G,w),6)-fn(poly(G,w),10)*fn(comb1,9))
  y=nov(g)/D
  assert y.resultant(nov(h),'d').gcd(y.resultant(test,'d'))==1
 print("m >= 7 lambda: singular and two regular last roots eliminated")
if __name__=='__main__':
 generic();small();large()
