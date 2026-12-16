"""Four unknowns, seven exact analytic rows in the nonzero cubic-square chart.
Unramified quadratic lifted by L^2+10L+6=0 and pi^e=13/K.
"""
from flint import ctx,fmpz_mod_poly_ctx,nmod_poly
from pathlib import Path
from math import comb
import os,ctypes,sys
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.deep169 import full,det,conv
r=nmod_poly([0,1],13)
f=r*r+10*r+6
def run(n,limit=10):
 e,K=((1,1) if n<=4 else ((8,4)if n==5 else (8,5)))
 digits=(limit+12+e-1)//e+1
 mod=13**digits
 R=fmpz_mod_poly_ctx(mod)
 t=R.gen();F=t**e-13*pow(K,-1,mod)
 O=0*t;I=O+1
 class A0:
  __slots__=('a','b')
  def __init__(self,a,b):self.a=a;self.b=b
  def __add__(self,w):
   if type(w)==int:return A0(self.a+w,self.b)
   return A0(self.a+w.a,self.b+w.b)
  __radd__=__add__
  def __neg__(self):return A0(-self.a,-self.b)
  def __sub__(self,w):return self+(-w)
  def __rsub__(self,w):return (-self)+w
  def __mul__(self,w):
   if type(w)==int:return A0(self.a*w,self.b*w)
   if not w.b:return A0((self.a*w.a)%F,(self.b*w.a)%F)
   if not self.b:return A0((w.a*self.a)%F,(w.b*self.a)%F)
   c=self.b*w.b
   return A0((self.a*w.a-6*c)%F,(self.a*w.b+self.b*w.a-10*c)%F)
  __rmul__=__mul__
  def __pow__(self,j):
   if j==0:return one
   if j==1:return self
   u=self**(j//2);v=u*u
   return v*self if j%2 else v
  def __bool__(self):return bool(self.a or self.b)
  def __repr__(self):return str((self.a,self.b))
 one=A0(I,O);o=A0(O,O);l=A0(O,I);pi=A0(t%F,O)
 def div(p,d):
  def raw(a):
   if not a:return O
   v=[0]*e
   for i,c in enumerate(a.coeffs()):
    k=max((d-i+e-1)//e,0)
    assert not int(c)%13**k
    v[(i-d)%e]=int(c)//13**k*K**k
   return R(v)
  return A0(raw(p.a),raw(p.b))
 def down(a,d=0):
  g=div(a,d)
  return nmod_poly([int(g.a[0]),int(g.b[0])],13)
 def up(a):return one*int(a[0])+l*int(a[1])
 def inv(a):
  w=up(down(a).xgcd(f)[1])
  for _ in range(7):w=w*(2-w*a)
  assert not 1-a*w
  return w
 half=pow(2,-1,mod)
 Kx=[1]+[13*comb(12,j)*pow(13+j,-1,mod)%mod for j in range(1,13)]
 Vx=[comb(12,j)for j in range(13)]
 W=[comb(13,j)for j in range(14)]
 A=(one*2+l if 2<=n<=4 else one)
 def func(seed):
  c,b,Z,U=seed
  z=pi*Z
  if n<=4: B=b;q=13*U
  elif n==5:B=z*b;q=13*U
  else:B=z-z*z+z**4*b;q=z**5*U
  m=inv(c)
  Y=[o]*13+[one,B*z*m,A*z*z*m,z**3*m]
  VV=[q*x-(one+q)*y for x,y in zip(Vx,Kx)]
  # [X^13...32]Y^2, descending long division by (X+1)^13.
  def residual():
   Z=[conv(Y,Y,13+j)for j in range(20)]
   for j in range(6,-1,-1):
    M=Z[13+j]
    for k in range(13): Z[j+k]-=M*W[k]
   return [Z[i]-Z[13]*VV[i]for i in range(13)]
  for _ in range(1+(e*digits+1)//(1 if e==1 else 2)):
   a=residual()
   if not any(a):break
   for j in range(13):Y[j]-=half*a[j]
  assert not any(residual())
  S=[one,A,B,c]+[c*z**(13-i)*Y[i] for i in range(12,-1,-1)]
  if e==1:
   g=[o]*3+[div(conv(Y,Y,j),2)for j in range(3,13)]
   v=[g[i]*z**(10-i) for i in range(11)]+[o,o]
   L,G,D=full(S,v,mod)
   cond=[D*g[j]-z**(j-10)*G[j] for j in [12,11]]
  else:
   g=[o]*3+[div(conv(Y,Y,j),min(j,10))for j in range(3,13)]
   m=inv(Z)
   v=[g[i]*m**i for i in range(11)]+[o,o]
   L,G,D=full(S,v,mod)
   cond=[D*g[j]-pi**(j-10)*Z**j*G[j] for j in [12,11]]
  assert down(D)
  return cond+L
 if n<=4:
  B,C=(4*one,8*one) if n<=1 else (2*l+1,l)
  q=[one*2,6*l+12,2*one,6*l+12,7*l+4][n]
  a=one*9 if n in [0,2] else q+4
  seed=[C,B,a*C*inv(2*B),q]
 elif n==5:
  seed=[11*one,7*one,one,4*one]
 else:
  Q=5*(l+5)
  seed=[11*one,12*11*inv(2*Q),one,Q]
 seed=[up(down(z))for z in seed]
 y=func(seed);print('case',n,'seed',[down(a)for a in seed], 'residue',[down(x)for x in y])
 assert not any(down(a) for a in y)
 J=[]
 for i in range(4):
  v=func([a+int(i==j)*pi for j,a in enumerate(seed)])
  J.append([down(w-z,1)for w,z in zip(v,y)])
 J=list(map(list,zip(*J)))
 d=det(J[:4])%f;print('det',d);assert d
 def solve(v):
  W=[a+[b]for a,b in zip(J,v)]
  for j in range(4):
   k=next(k for k in range(j,4)if W[k][j])
   W[k],W[j]=W[j],W[k]
   h=W[j][j].xgcd(f)[1]
   W[j]=[x*h%f for x in W[j]]
   for k in range(7):
    if k!=j:W[k]=[(x-W[k][j]*y)%f for x,y in zip(W[k],W[j])]
  return [w[-1]for w in W]
 for j in range(1,limit+1):
  z=solve([down(-w,j)for w in y])
  seed=[a+pi**j*up(x) for a,x in zip(seed,z)]
  y=func(seed)
  assert not any(down(w,j)for w in y[:4])
  assert all(down(w,j)==-a for w,a in zip(y[4:],z[4:]))
  if any(z[4:]):
   bad=[down(w,j) for w in y[4:]]
   print('contradiction order',j,'remainder',bad)
   expect=[(1,0,3),(3*r+7,0,9*r+8),(7*r+8,11*r+1,0),(6*r+8,10*r+4,0),(12*r+7,9*r+6,0),(4,1,4),(7,5,7)]
   assert j==(6 if n<=4 else 1)
   assert all(x==y for x,y in zip(bad,expect[n]))
   return j,bad
 raise RuntimeError('more precision needed')
if __name__=='__main__':
 for n in range(7):run(n)


