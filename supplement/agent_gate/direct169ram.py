"""Direct uncentered expansion in integer arrays, pi^8=13/11."""
from math import comb
class Pair:
 p=13**7
 scale=13*pow(11,-1,p)%p
 def __init__(self,*a):
  self.data=[int(v)%self.p for v in a]+[0]*(8-len(a))
  assert len(self.data)==8
 def __add__(self,v):
  if type(v)is int:v=Pair(v)
  return Pair(*(a+b for a,b in zip(self.data,v.data)))
 __radd__=__add__
 def __neg__(self):return Pair(*[-v for v in self.data])
 def __sub__(self,v):return self+(-v)
 def __rsub__(self,v):return v+(-self)
 def __mul__(self,v):
  if type(v)is int:v=Pair(v)
  L=[0]*8
  for i,a in enumerate(self.data):
   for j,b in enumerate(v.data):
    L[(i+j)%8]+=a*b*(self.scale if i+j>=8 else 1)
  return Pair(*L)
 __rmul__=__mul__
 def __pow__(self,n):
  x=Pair(1)
  for i in range(n):x=x*self
  return x
 def __truediv__(self,n):return self*pow(n,-1,self.p)
 def divide(self,k):
  y=self.data
  for _ in range(k):
   assert y[0]%13==0
   y=y[1:]+[11*(y[0]//13)]
  return Pair(*y)
 def digit(self,k):return self.divide(k).data[0]%13
def direct(vals):
 c,v,m2,m3,m4,z,u=[Pair(*h)for h in vals]
 A=Pair(1);pi=Pair(0,1)
 m1=pi**2*v
 Z=pi*z
 g=Z*c*c*(pi**2*u-2)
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
 for v in J[7:]+G[13:]:v.divide(40)
 E=[f.divide(26)for f in G[:13]]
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
 print('direct',R)
 return R
