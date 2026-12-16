"""Formal jets at D=(x+1)^3 after translation. F_13, no floating point."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import ctx as threads
threads.threads=1
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx as ctx
T=ctx.get(('t','a','b','g','z'),13); t,a,b,g,z=T.gens()
I=t**0;o=t*0
def cut(f):return T.from_dict({m:c for m,c in f.to_dict().items() if m[0]<=38})
def conv(A,B,k):return cut(sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),o))
def coeff(f,k):return T.from_dict({(0,)+m[1:]:c for m,c in f.to_dict().items() if m[0]==k})
def expand(e):
 A=a*t**2;C=b*t**(3+e);G=g*t**6;Z=z*t**(11+e)
 D=[C,A,o,I]
 W=[o]*10+[I/2]+[o]*2
 for _ in range(21):
  w=W[:]
  for k in range(13):
   m=(10-k)%13
   W[m]=cut((I if k==0 else o)/2-A*w[(m+2)%13]-C*w[(m+3)%13]-G*conv(w,w,(m+3)%13+13)/2)
 M=[conv(D,D,i)for i in range(7)]
 for j in range(3):
  M[j]+=cut(2*G*conv(D,W,13+j))
 S=[I,o,A,C]+[o]*12+[o]
 for j in range(13):S[16-j]=cut(G*W[j]-D[j] if j<4 else G*W[j])
 B=[I]
 for j in range(1,10):B.append((S[j]-conv(B,B,j))/2)
 V=[conv(W,W,j)+conv(W,W,j+13)for j in range(13)]
 # y^7 coefficient V0=10, lambda/gamma^2=1/18=8
 R=[V[12-i] for i in range(4)]
 R[3]+=cut(8*Z*2)
 L=[]
 for j in range(4):L.append(R[j]-conv(B,L,j))
 F=B[9]
 u=L[1]
 d=cut(2*L[3]-B[3]*L[0])
 q=cut(2*L[2]*L[3]-L[0]**2*B[5]-M[3]*(2*L[0]*L[2]-L[0]**2*B[2]))
 return F,u,d,q,L,B,M

def layers():
 for e in (0,13):
  f,u,d,q,L,B,M=expand(e)
  X,Y,D,Q=[coeff(r,j+e)for r,j in zip((f,u,d,q),(9,9,11,21))]
  for r,j in zip((f,u,d,q),(9,9,11,21)):
   assert all(m[0]>=j+e for m in r.monoms())
  q0=Q.compose(t,a,b,g,-D.subs({'z':0})/6)
  if not e:
   assert X==10*b*(a**3+10*b*b+5*g)
   assert Y==5*b*(a**3+5*b*b+4*g)
   assert D==9*a*b*(a**3+b*b+4*g)+6*z
   assert q0.subs({'g':8,'b':1})%(a**3-2)==10*I
   print("Weight 21 obstruction = 10")
   continue
  assert X==9*a**8*g+3*a**5*g**2+10*a**3*b+6*a**2*g**3+11*b*g
  assert Y==10*a**11+5*a**8*g+5*a**3*b+4*a**2*g**3+7*b*g
  assert D==3*a**12+12*a**9*g+9*a**4*b+4*a**3*g**3+10*a*b*g+2*g**4+6*z
  X,Y,Q=[r.subs({'a':1})for r in (X,Y,q0)]
  assert Q==7*(b+g**3+7*g*g+8*g)*(g+9)**2
  assert X.resultant(Y,2).gcd(X.resultant(Q,2))==(g+9)*(g+11)
  J=X.derivative(2)*Y.derivative(3)-X.derivative(3)*Y.derivative(2)
  for v,k in [(2,7),(4,6)]:
   assert X.subs({'g':v}).degrees()[2]==1
   assert not X.subs({'g':v,'b':0})and not Y.subs({'g':v,'b':0})
   assert J.subs({'g':v,'b':0})==k*I
  print("Weight 34 branches, two Jacobians OK")
layers()
from flint import nmod_poly as P
t=P([0,1],13); I=t**0; o=t*0
def cv(A,B,k,n):return sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),o).truncate(n)
def local(A,C,G,n=90):
 D=[C,A,o,I]
 W=[o]*10+[I/2]+[o]*2
 for _ in range(n//2+3):
  w=W[:]
  for k in range(13):
   m=(10-k)%13
   W[m]=((I if k==0 else o)/2-A*w[(m+2)%13]-C*w[(m+3)%13]-G*cv(w,w,(m+3)%13+13,n)/2).truncate(n)
  if W==w:break
 M=[cv(D,D,i,n)for i in range(7)]
 for j in range(3): M[j]+=2*G*cv(D,W,13+j,n)
 S=[I,o,A,C]+[o]*12+[o]
 for j in range(13):S[16-j]=G*W[j]-D[j] if j<4 else G*W[j]
 B=[I]
 for j in range(1,10):B.append((S[j]-cv(B,B,j,n)).truncate(n)/2)
 V=[cv(W,W,j,n)+cv(W,W,j+13,n)for j in range(13)]
 return B,V,M,W

def exact_curves():
 for k in (2,4):
  G=k*t**3;D=[o,t,o,I]
  W=[6*t**5+9*t**2*G,o,7*t**4+2*t*G,o,6*t**3+8*G,o,7*t**2,o,6*t,o,7*I,o,o]
  W2=[cv(W,W,i,100)for i in range(25)]
  P0=[2*cv(D,W,i,100)-(I if not i else o)+G*(W2[i+13]if i<12 else o)for i in range(16)]
  assert all(not (P0[i]+(P0[i+13]if i<3 else o))for i in range(13))
  assert not W2[9] and not W2[11]and not W2[22]and not W2[24]
 print("Exact polynomial curves for g=2,4 checked")
exact_curves()
def direct():
 from lastgate import forms
 from math import comb
 # Independent high-equation check. Undo translation by x=y-1 before subtracting.
 def recover(a0,b0,G,Z):
  A,C=a0*t**15,b0*t**42
  B,V,M,W=local(A,C,G,90)
  def power(k):
   return [I*comb(k,j)*(-1)**(k-j)for j in range(k+1)]
  x26=power(26);x13=power(13)+[o]*19
  lam=8*G**2
  y=[cv(x26,M,j,90)+G*x13[j]+
     lam*(cv(power(2),M,j,90)+Z*cv(power(4),M,j,90)/2+Z*Z*cv(power(6),M,j,90)/3)
     for j in range(33)]
  F,L,j,e,q=forms(y[::-1])
  assert all(not F[i].truncate(80) for i in (17,18,19))
  def layer(p,k):
   assert not p.truncate(k)
   return int(p[k])
  assert not L[1].truncate(60)
  print("Direct degrees 48,48,24",layer(-F[9]/2,48),layer(F[21],60),layer(2*L[3]-B[3]*L[0],36))
  assert layer(-F[9]/2,48)==(2+6*a0**2+11*b0)%13
  assert layer(F[21],60)==(9+4*a0**2+7*b0)%13
  assert layer(L[0],33)==7*a0%13
  assert layer(B[3],42)==7*b0%13
  assert not (2*L[3]-B[3]*L[0]).truncate(37)
  assert int(B[5][18])==11
 for a0,b0 in [(0,0),(1,0),(0,1),(1,2)]:recover(a0,b0,t**6,4*t**24)
direct()
def cross21():
 from lastgate import forms
 from math import comb
 def raw(A,C,G,Z,n):
  B,V,M,W=local(A,C,G,n)
  def power(k):return [(-1)**(k-j)*comb(k,j)*I for j in range(k+1)]
  p=[cv(power(26),M,j,n)+G*(power(13)[j]if j<=13 else o)+8*G**2*(
     cv(power(2),M,j,n)+Z*cv(power(4),M,j,n)/2+Z*Z*cv(power(6),M,j,n)/3)for j in range(33)]
  F,L,J,E,Q=forms(p[::-1])
  return (F,L,Q,M)
 for gr in (2,4):
  G=gr*t**6
  F,L,Q,M=raw(t**2,o,G,t**31,90)
  assert not F[9].truncate(60) and not F[21].truncate(60)
  i=int((2*L[3])[43])
  assert i==6*(gr**2)%13
 # Interpolate the homogeneous weight-21 obstruction in A and reduce mod A^3-2.
 y=o
 for a0 in range(13):
  G=8*t**6;C=t**3;A=a0*t**2
  Z=(-9*a0*(a0**3+1+4*8)*pow(6,-1,13)%13)*t**11
  F,L,Q,M=raw(A,C,G,Z,58)
  R=Q[2]-M[3]*Q[0]
  y+=int(R[45])*(I-(t-a0)**12)
 print("Weight 21 from original polynomial",y%(t**3-2))
 assert y%(t**3-2)==10*I
cross21()

