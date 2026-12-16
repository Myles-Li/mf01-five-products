"""Integer first derivatives and one further layer on the double-endpoint curve."""
from math import comb
from fractions import Fraction
def coef(m,j):
 # [h^m]/13 of ((y-h)^2-1)^13, divided by y^(m mod 2), coefficient Y^j
 k=0
 for r in range((m+1)//2,m+1):
  i=2*r-m
  X=i//2
  if 0<=j-13+r<=X:
   k+=(comb(13,r)//13)*comb(r,i)*(-2)**i*comb(X,j-13+r)
 return k
def poly(entries):
 r=[0]*33
 for n,d,v in entries:
  for i in range(n+1):r[32-d-2*i]+=v*comb(n,i)*(-1)**(n-i)
 return r
def conv(U,V,j):return sum(U[i]*V[j-i]for i in range(max(0,j-len(V)+1),min(j+1,len(U))))
def mul(U,V):return [conv(U,V,j)for j in range(len(U)+len(V)-1)]
def root(P,D,k,m):
 v=pow(2,-1,m);s=[1];ds=[0]
 for i in range(1,k+1):
  s.append(((P[i]-conv(s,s,i))*v)%m)
  ds.append((D[i]*v-conv(ds,s,i))%m)
 return s,ds
def forms(P,D,m):
 S,dS=root(P,D,16,m);B,dB=root(S,dS,8,m)
 G=[(conv(S,S,j)-P[j])%m for j in range(33)]
 dG=[(2*conv(S,dS,j)-D[j])%m for j in range(33)]
 J=[(conv(B,B,j)-S[j])%m for j in range(17)]
 dJ=[(2*conv(B,dB,j)-dS[j])%m for j in range(17)]
 L=[];dL=[]
 for j in range(4):
  L.append((G[20+j]-conv(B,L,j))%m)
  dL.append((dG[20+j]-conv(dB,L,j)-conv(B,dL,j))%m)
 R=[(G[20+j]-conv(B,L,j))%m for j in range(10)]
 dR=[(dG[20+j]-conv(dB,L,j)-conv(B,dL,j))%m for j in range(10)]
 v=pow(2,-1,m)
 assert B[1]==dB[1]==0
 def tr(j):return (dR[j+4]-dB[j]*R[4]-B[j]*dR[4])%m
 return (G[18],L[0],L[2],B[2],(R[6]-B[2]*R[4])%m),[dJ[9],dG[17],dG[19],dL[1],dR[5],dL[3],dB[3],dB[5],tr(3),tr(5)]
def solve(A,rhs,m):
 v=[row[:]+[b]for row,b in zip(A,rhs)];n=len(v)
 for i in range(n):
  k=next(j for j in range(i,n)if v[j][i]%13)
  v[i],v[k]=v[k],v[i]
  inv=pow(v[i][i],-1,m)
  v[i]=[x*inv%m for x in v[i]]
  for j in range(n):
   if j!=i:v[j]=[(x-y*v[j][i])%m for x,y in zip(v[j],v[i])]
 return [r[-1]for r in v]
def decomp(t,s,z,K):
 # even polynomial in y through error of order >2
 U=t+1
 N=poly([(3,0,1),(2,0,U+2*s),(1,0,s*s+2*s*U),(0,0,U*s*s+K)])[26:]
 A=poly([(13,0,1),(11,0,13*z*coef(2,11)),(12,0,13*z*coef(2,12))])[6:]
 return mul(A,N)
def state(t,s,z):
 K=0;m=13**3;D=[0]*33
 def f(K):return forms(decomp(t,s,z,K),D,m)[0][0]
 assert f(0)%13==0
 for j in [13,169]:
  slope=((f(K+j)-f(K))//j)%13
  K+=j*(-(f(K)//j)*pow(slope,-1,13)%13)
 assert f(K)==0
 P=decomp(t,s,z,K)
 F=forms(P,D,m)[0]
 assert F[1]%13==F[2]%13==0
 return K,P,F
def direction(j):
 if j>=0:return poly([(j,1,1)])
 r=[0]*33
 for i in range(13):
  x=Fraction(13*comb(12,i)*(-1)**i,2*i+1)
  r[31-2*i]=x.numerator*pow(x.denominator,-1,169)%169
 return r
def response(t,s,z):
 K,P,(f18,l4,l2,b6,e)=state(t,s,z)
 cols=[forms(P,direction(j),169)[1]for j in (14,13,-1,12,11,10,9,8)]
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 Q=l4//13;R=l2//13
 assert Q%13 and (2*R-b6*Q)%13==0
 ratio=(R*pow(Q,-1,169))%169
 A=[[col[j]for col in cols[:5]]for j in range(5)]
 def apply(v):
  rhs=[-dot(row,v)for row in list(zip(*cols[5:]))[:5]]
  u=solve(A,rhs,169)
  y=[dot(row,u+v)%169 for row in zip(*cols)]
  assert not any(y[:5])
  # L1 and B3 conditions
  a=(2*y[5]-l4*y[6])%169
  b=(e*(y[7]-ratio*y[6])-(2*ratio-b6)*(ratio*y[8]-y[9]))%169
  return a,b,u
 return K,apply
if __name__=='__main__':
 print([(m,[coef(m,i)%13 for i in range(13-m,14-(m+1)//2)])for m in (2,3,5,7)])
 t=-2;V=t+1;z=(-2*V*V*pow(3,-1,13))%13
 K,al=response(t,0,13*z)
 print('K',K,'z',z,'response',al([1,0,0]))
 C=K//13%13
 for x in range(13):
  u=2*V*x
  a=z*(coef(3,10)*u+coef(3,11)*C)+z*z*(coef(5,8)+coef(5,9)*V)
  b=9*z*z*V
  if (a-al([1,0,0])[2][4]*b)%13==0:
   print('s1',x)
   d9=z*z*(coef(5,8)*u+coef(5,9)*C)+z**3*(coef(7,6)+coef(7,7)*V)
   d8=z*z*coef(5,8)*C+z**3*coef(7,6)*V
   d9=d9*pow(b,-1,13)%13;d8=d8*pow(b,-1,13)%13
   print('d9,d8',d9,d8)
   for v in (0,1):
    K,al=response(t+13*v,13*x,13*z)
    print('v',v,'K',K,'vals',al([1,d9*13,d8*13]))
