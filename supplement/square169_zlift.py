"""Analytic branch verification for z=1, T small. u^2=13. Truncate in s and u independently."""
from flint import fmpz_mod_poly_ctx,ctx
from math import comb
if not __debug__: raise RuntimeError("enable assertions")
ctx.threads=1

def setup(n=28,prec=15):
 global N,prec_p,M,R,S,U,O,I,h2
 N,prec_p=n,prec
 M=13**prec
 R=fmpz_mod_poly_ctx(M)
 O=Z(R([]),R([]));I=O+1;S=Z(R([0,1]),R([]));U=Z(R([]),R([1]))
 h2=pow(2,-1,M)

class Z:
 __slots__='a','b'
 def __init__(self,a,b):self.a=a;self.b=b
 def __add__(x,y):
  if isinstance(y,Z):return Z(x.a+y.a,x.b+y.b)
  return Z(x.a+y,x.b)
 __radd__=__add__
 def __neg__(x):return Z(-x.a,-x.b)
 def __sub__(x,y):return x+-y
 def __rsub__(x,y):return (-x)+y
 def __mul__(x,y):
  if not isinstance(y,Z):return Z(x.a*y,x.b*y)
  return Z(x.a.mul_low(y.a,N)+13*x.b.mul_low(y.b,N),x.a.mul_low(y.b,N)+x.b.mul_low(y.a,N))
 __rmul__=__mul__
 def __pow__(x,n):
  if n==0:return I
  if n==1:return x
  a=x**(n//2);b=a*a
  return b*x if n%2 else b
 def __bool__(x):return bool(x.a) or bool(x.b)
 def __eq__(x,y):return not (x-y)
 def div_p(x,k=1):
  q=13**k
  def f(a):
   c=list(map(int,a.coeffs()))
   assert all(t%q==0 for t in c)
   return R([t//q for t in c])
  return Z(f(x.a),f(x.b))
 def cut(x,dp):
  def f(a):return R([int(c)%(13**dp) for c in a.coeffs()])
  return Z(f(x.a),f(x.b))
 def terms(x):return [list(map(int,c.coeffs())) for c in (x.a,x.b)]
 def __repr__(x):return str(x.terms())

def sq(w,i):
 a=max(0,i-len(w)+1)
 return sum((w[j]*w[i-j] for j in range(a,(i+1)//2)),O)*2+(O if i%2 else w[i//2]**2)

def inputs(H):
 # in X-H
 d=[O]*27;h=[O]*26
 for r in range(14):
  d[2*r]=I*((-1)**(13-r)*comb(13,r))
  if r<13:h[2*r+1]=I*((-1)**(12-r)*comb(12,r)*13*pow(2*r+1,-1,M)) if r!=6 else I*comb(12,6)
 def translate(v):
  v=v[:]
  for i in range(len(v)-2,-1,-1):
   for j in range(i,len(v)-1):v[j]-=H*v[j+1]
  return v
 return translate(d),translate(h)

# Odd entries in exterior expressions are stored divided by rho^3.
def prod(a,b,i):
 return sum((a[j]*b[i-j]*(S**3 if (j%2 and i%2==0) else 1)
  for j in range(max(0,i+1-len(b)),min(i+1,len(a)))),O)
def gate(w,A):
 v=[I,O,I,A]+[w[16-j]*S**((j-2-3*(j%2))//2) for j in range(4,14)]
 B=[I]
 for j in range(1,9):B.append((v[j]-prod(B,B,j))*h2)
 return B, [prod(B,B,j)-v[j] for j in (9,10,11,13)]
def residual(w,A,g,d,h):
 top=[O]*7
 for j in range(6,-1,-1):
  top[j]=sq(w,26+j)-sum((top[k]*d[26+j-k] for k in range(j+1,7)),O)
 F=[O]*3
 for j in range(3,26):
  F.append(sq(w,j)-g*h[j]-sum((top[k]*d[j-k] for k in range(min(j+1,7))),O))
 B,J=gate(w,A)
 return F,B,J

def inner(H,T,state):
 d,h=inputs(H)
 if state is None:
  w=[O]*17;w[1]=-H**13
  A=g=O
 else:w,A,g=state;w=w[:]
 w[16]=S;w[15]=O;w[14]=I;w[12]=7*U*T
 for turn in range(2*(N+prec_p)+8):
  w[13]=S*A
  F,B,J=residual(w,A,g,d,h)
  if not J[0] and not any(F[13:]):
   return (w,A,g),F,B,J
  A-=J[0]*(16*pow(5,-1,M))
  g+=F[13]
  for j in range(12):w[j]-=F[14+j]*h2
 raise ValueError('inner iteration')
def eq9(F,B):return F[9]-2*S*F[7]+2*S*B[3]*F[10]-2*(B[3]-B[5])*F[12]
def solve(a,b,show=False):
 H=I*a;T=I*b;state=None
 f=pow(10*a**4+33*a**2+2,-1,13);c=6*a*a+2;e=pow(20*a*b,-1,13)
 for turn in range(2*(N+prec_p)+8):
  state,F,B,J=inner(H,T,state)
  v=eq9(F,B);r=F[11]
  if show:print(turn, vp(v), vp(r),flush=True)
  if not v and not r:return H,T,state,F,B,J
  dh=-f*v.div_p()
  H=(H+dh).cut(prec_p-1)
  T=(T-e*(r.div_p()+c*dh)).cut(prec_p-1)
 raise ValueError('outer iteration')

def vp(x):
 def v(t):
  if not t:return 2*prec_p
  i=0
  while t%13==0:i+=1;t//=13
  return i
 return min([2*prec_p]+[j+min(2*v(int(c)),1+2*v(int(d))) for j,(c,d) in enumerate(zip([x.a[i]for i in range(N)],[x.b[i] for i in range(N)]))])



def last(F,B,J):
 G=[F[12-j]*S**((j-3*(j%2))//2) if j!=1 else O for j in range(10)]
 L=[G[0],O,G[2]-G[0]*B[2],G[3]-G[0]*B[3]]
 E=[G[j+4]-prod(B,L,j+4) for j in range(6)]
 assert not E[1]
 def proj(P):return [P[j]-P[0]*B[j]for j in (2,3,5)]
 pi=proj(E)
 Q=proj([prod(L,L,j) for j in range(6)])
 return [(4*j,-4*e,q) for j,e,q in zip(J[1:],pi,Q)]
def elim(rows):
 (a,b,c),(d,e,f),(g,h,j)=rows
 det=a*(e*j-f*h)-b*(d*j-f*g)+c*(d*h-e*g)
 def res(A,B):
  a,b,c=A;d,e,f=B
  return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
 return [det,res(rows[0],rows[1]),res(rows[0],rows[2]),res(rows[1],rows[2])]
def series(a,b,verbose=False,save=False):
 H,T,state,F,B,J=solve(a,b)
 if save:
  import json
  from pathlib import Path
  w,A,g=state
  payload=[q.terms()for q in [H,T,A,g,*w]]
  Path(__file__).with_name("square169_z"+str(a)+".json").write_text(json.dumps([N,prec_p,payload]),encoding="ascii")
 vals=elim(last(F,B,J))
 out=[]
 for v in vals:
  assert not v.a.truncate(2) and not v.b.truncate(2)
  y=v.div_p(2)
  out.append(Z(y.a.right_shift(2),y.b.right_shift(2)))
  if verbose:print(profile(out[-1]))
 return out
def profile(x):
 def val(t):
  if not t:return 2*prec_p
  i=0
  while t%13==0:i+=1;t//=13
  return i
 return [min(2*prec_p-4,2*val(int(x.a[i])),1+2*val(int(x.b[i])))for i in range(N-2)]

def check_span(eqs,limit):
 assert N>=limit+3 and 2*prec_p>=limit+7
 # Unit coefficient of u^i s^j in each associated graded digit.
 basis={}
 def lead(w):
  for k in range(limit+1):
   for j in range(k+1):
    i=k-j
    term=int((w.b if i%2 else w.a)[j])//(13**(i//2))%13
    if term:return (i,j),term
  return None,0
 for e in eqs:
  for j in range(limit+1):
   w=e*S**j
   for i in range(limit+1-j):
    q=w
    while True:
     k,t=lead(q)
     if not t:break
     if k not in basis:
      basis[k]=q*pow(t,-1,13)
      break
     q-=t*basis[k]
    w=w*U
 for k in range(limit+1):
  if all((k-j,j) in basis for j in range(k+1)):
   print('all monomials at degree',k,flush=True)
   return k
 print('recall with more precision',[(limit-j,j) for j in range(limit+1) if (limit-j,j) not in basis],flush=True)

def check():
 from flint import nmod_poly
 x=nmod_poly([0,1],13)
 def k(j):
  return -sum(pow(r,-1,13)*comb(2*r,j-2)*(-x)**(2*r+2-j) for r in range(1,7) if 2*r+2>=j)
 assert k(11)==2*x**3+2*x and k(9)==2*x*(x*x-4)*(x*x-36)
 setup(22,13)
 for a,b,d in [(2,5,16),(6,4,14)]:
  assert (10*a*b*b+int(k(11)(a)))%13==0 and k(9).derivative()(a)
  print("branch",a,b,flush=True)
  assert check_span(series(a,b,True,True),18)==d
if __name__=="__main__":check()
