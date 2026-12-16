"""Direct expansion of the terminal lift, using only integer pairs modulo 13^28."""
from math import comb
class Pair:
 p=13**28
 def __init__(self,a=0,b=0):
  self.a=a%self.p
  self.b=b%self.p
 def __add__(self,v):
  if type(v) is int:v=Pair(v)
  return Pair(self.a+v.a,self.b+v.b)
 __radd__=__add__
 def __neg__(self):return Pair(-self.a,-self.b)
 def __sub__(self,v):return self+(-v)
 def __rsub__(self,v):return v+(-self)
 def __mul__(self,v):
  if type(v) is int:v=Pair(v)
  return Pair(self.a*v.a-6*self.b*v.b,self.a*v.b+self.b*v.a-10*self.b*v.b)
 __rmul__=__mul__
 def __pow__(self,n):
  x=Pair(1)
  for _ in range(n):x=x*self
  return x
 def __truediv__(self,n):return self*pow(n,-1,self.p)
 def divide(self,k):
  assert self.a%(13**k)==self.b%(13**k)==0
  return Pair(self.a//13**k,self.b//13**k)
 def digit(self,k):
  z=self.divide(k)
  return z.a%13,z.b%13
def direct(mode,vals):
 c,m1,m2,m3,m4,z,u=[Pair(*v)for v in vals]
 A=Pair(1) if mode==1 else Pair(2,1)
 Z=13*z
 g=Z*c*c*(13*u-2)
 M=[c*c,m1,m2,m3,m4,2*A,Pair(1)]
 P=[Pair()]*33
 for i in range(14):
  for j,v in enumerate(M):P[2*i+j]+=comb(13,i)*(-Z**2)**(13-i)*v
 for i in range(13):
  P[2*i+1]+=g*comb(12,i)*(-Z**2)**(12-i)*(Pair(13)/(2*i+1)if i!=6 else Pair(1))
 def square(V):
  A=[Pair()]*(2*len(V)-1)
  for i,x in enumerate(V):
   for j,y in enumerate(V):A[i+j]+=x*y
  return A
 def root(V):
  n=len(V)//2
  B=[Pair()]*n+[Pair(1)]
  for j in range(n-1,-1,-1):
   B[j]=(V[j+n]-square(B)[j+n])/2
  return B
 S=root(P);B=root(S)
 J=[x-y for x,y in zip(square(B),S)]
 G=[x-y for x,y in zip(square(S),P)]
 for v in J[7:]+G[13:]:v.divide(28)
 E=[f.divide(18)for f in G[:13]]
 L=[Pair()]*5
 for j in (4,3,2,1):
  L[j]=E[j+8]
  for i in range(9):E[i+j]-=L[j]*B[i]
 d=B[7]/2
 (L[3]-d*L[4]).divide(9)
 (E[7]-B[7]*E[8]).divide(9)
 def proj(F):
  V=[F[i]-F[8]*B[i]for i in range(8)]
  return (V[6],V[5],V[3]-d*V[4])
 j,e,q=map(proj,(J,E,square(L)))
 def w(x,y):return x[r]*y[s]-y[r]*x[s]
 R=[];dd=Pair()
 for i in range(3):
  r,s=(i+1)%3,(i+2)%3
  dd+=j[i]*w(e,q)
  R.append((w(j,q)**2-4*w(j,e)*w(e,q)).digit(7))
 dd.divide(9)
 print('direct',mode,R)
 return R
