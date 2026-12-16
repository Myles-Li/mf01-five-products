from zeroaxis169 import *
from flint import nmod_poly
Z=nmod_poly([0,1],13)
def V(x):return nmod_poly([x%13],13)
def raw(w):
 z=Z
 a,b,c,d,f,g,t=w
 a=a*z*z;b=b*z;c=c*z;d=d*z;f=f*z;g=g*z
 m=[V(1),a,b,c,d,V(1),f]
 P=[z*z*h for h in m]+[V(0)]*26
 for i in range(1,13):
  for j,v in enumerate(m):
   P[26-2*i+j]+=z**(i-1)*t*v*pow(i,-1,13)
 for j in range(13):
  P[31-2*j]+=g*z*z*(V(1) if j==6 else t*z**(4+j)*pow(2*j+1,-1,13))
 assert all(not p%(z*z) for p in P[:17])
 R=[p//(z*z)for p in P[:17]]
 S=root2(R,16)
 B=root2(S,8)
 J7=sq(B,9)-S[9]
 G={i:sq(S,i)*z*z-P[i]for i in range(17,30)}
 L=[]
 for j in range(4):
  L.append(G[j+20]-sum(L[k]*B[j-k]for k in range(j)))
 E={i:G[i]-sum(L[j]*B[i-20-j]for j in range(4)if i-20-j<=8)for i in range(24,30)}
 h=B[1]*7
 f21=L[1]-h*L[0]
 f25=E[25]-B[1]*E[24]
 S2=2*L[3]+(B[1]-2*a)*L[2]+(a*(B[2]-h*h)-B[3])*L[0]
 q=[sq(L,i)-B[i]*L[0]*L[0]for i in range(6)]
 S3=q[5]-h*q[4]-(c-h*b)*q[2]
 raw=[J7,G[17],G[18],G[19],f21,f25,S2,S3]
 out=[]
 for d,v in zip([1,3,3,3,3,2,3,4],raw):
  assert not(v%(z**d))
  out.append(v//(z**d))
 return out
def sq(S,i):
 return sum(S[k]*S[i-k]for k in range(max(0,i-len(S)+1),min(len(S),i+1)))
def root2(P,n):
 S=[V(1)]
 for i in range(1,n+1):S.append(7*(P[i]-sum(S[j]*S[i-j] for j in range(1,i))))
 return S
def coefficient(w,n):return [int(p[n])for p in raw(w)]
if __name__=='__main__':
 w=[V(i)for i in [0,0,11,0,0,0,4]]
 print(coefficient(w,0))
