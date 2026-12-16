"""Direct Taylor checks on the two exceptional moment balances."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_poly as P,nmod_mat
from math import comb
def full(l):
 t=P([0,1],169);I=t**0;o=0*t
 def side(s,a,b):
  return [I,-3*s*I,3*I+t**2*a,s*(-I-t**2*a+t**3*b)]
 def coefficients(d):
  A=side(1,l*d+12*t*(1-l*l),I)
  B=side(-1,d,I*l)
  Y=[sum(A[i]*B[k-i]for i in range(max(0,k-3),min(3,k)+1))for k in range(7)]+[o]*20
  Y[8]=11*t**9
  def root(U,n):
   V=[I]
   for i in range(1,n+1):V.append(((U[i]-sum(V[j]*V[i-j]for j in range(1,i)))/2).truncate(24))
   return V
  s=root(Y,25);b=root(s,8)
  return [s[19]-s[17],s[21]-2*s[19]+s[17],sum(s[25-j]*b[j]for j in range(9))]
 A=coefficients(t**12)
 B=coefficients(o)
 V=[a-b for a,b in zip(A,B)]
 print(l,[[int(p[j])for p in V]for j in (14,23)])
 assert not any(int(f[14])%13 for f in V)
 return [(int(f[23])+4*(int(f[14])//13))*pow(l-1,-1,13)%13 for f in V]
def critical():
 X,V=[[comb(j,i)*7%13 for i in (6,5,3)]for j in (12,11)]
 def c(k):return (-1)**(k-1)*pow(k,-1,13)
 U=[2**9*9-9*2**8*3,-2**10*3,0]
 K=[2*c(5),2*c(4),3*c(2)]
 Q=[-11*7*comb(12,8),-11*7*comb(12,7),-11*10*comb(12,5)]
 Y=[(x+y+z)%13 for x,y,z in zip(U,K,Q)]
 assert Y==[1,1,11] and int(nmod_mat([X,V,Y],13).det())==8
 for l in [3,9]:assert full(l)==Y
 print("critical slope and direct root computation agree",Y)

if __name__=="__main__":critical()

def regular():
 # lambda=t^64 encodes a second indeterminate (all t-degrees <=50).
 t=P([0,1],169);I=t**0;o=0*t;l=t**64
 def side(s,a,b):
  return [I,-3*s*I,3*I+t**2*a,s*(-I-t**2*a+t**3*b)]
 A=side(1,I,6*t)
 B=side(-1,l,6*t*l*l)
 Y=[sum(A[i]*B[k-i]for i in range(max(0,k-3),min(3,k)+1))for k in range(7)]+[o]*20
 Y[8]=11*t**10
 Y[9]=3*t**12*(1-l)
 def root(U,n):
  V=[I]
  for i in range(1,n+1):V.append((U[i]-sum(V[j]*V[i-j]for j in range(1,i)))/2)
  return V
 s=root(Y,25);b=root(s,8)
 V=[s[21]-2*s[19]+s[17],sum(s[25-j]*b[j]for j in range(9))]
 for f,a in zip(V,(3,5)):
  W=[0]*5
  for j in range(1+f.degree()//64):
   assert not int(f[2+64*j])%13
   W[j%5]=(W[j%5]+int(f[12+64*j])+4*(int(f[2+64*j])//13))%13
  assert W==[a,13-a,0,0,0]
  print("ordinary",W)
if __name__=="__main__":regular()
