"""First jet at D=-3 in the finite separated triple-root proof."""
from flint import nmod_poly,nmod_mat,ctx
if not __debug__:raise RuntimeError('assertions required')
ctx.threads=1
from math import comb
p=13
m=p**6
z=nmod_poly([0,1],m);I=z**0;O=z*0
def conv(P,Q):
 return [sum((P[i]*Q[j-i]for i in range(max(0,j+1-len(Q)),min(j+1,len(P)))),O)for j in range(len(P)+len(Q)-1)]
def root(U,k):
 R=[I]
 for i in range(1,k+1):
  R.append((U[i]-sum((R[j]*R[i-j]for j in range(1,i)),O))*pow(2,-1,m))
 return R
def make(x):
 a,c,l,d,e,h,g,w=x
 h=h*z;g=g*z**4;w=w*z**6
 N=conv([I,-3*I,3+a*z,-1-a*z+z],[I,3*I,3+c*z,1+c*z-l*z])
 N[1]+=26*h
 T=[I,-2*h,d-1+h*h]
 P=N[:]
 for i in range(13):P=conv(P,T)
 for i in range(13):
  k=2*i+1
  u=g*comb(12,i)*(1 if k==13 else 13*pow(k,-1,m))*(d-1)**(12-i)
  for j in range(k+1):P[32-j]+=u*comb(k,j)*(-h)**(k-j)
 assert not P[1]
 S=root(P,16);B=root(S,8)
 J=[q-r for q,r in zip(conv(B,B),S)]
 G=[q-r for q,r in zip(conv(S,S),P)]
 L=[]
 for j in range(4):L.append(G[j+20]-sum((B[i]*L[j-i]for i in range(1,j+1)),O))
 R=[q-r for q,r in zip(G[20:],conv(B,L))]
 T0=[R[i]-B[i-4]*R[4]for i in range(5,10)]
 j1,j2,j3=J[10],J[11],J[13]
 e1,e2,e3=T0[1],T0[2],T0[4]
 U=[G[17],G[19],L[1],R[5],L[3]]
 V=[q-a0*pow(8,-1,m)*G[17]for q,a0 in zip(U[1:],[9,12,8,2])]
 r,s,t=L[0],L[2],V[3]
 Q1=r*(2*s-B[2]*r)
 Q2=2*r*t-B[3]*r*r
 Q3=2*s*t-B[5]*r*r
 return [J[9],G[17],G[18],*V[:3],Q1-4*w*(e1-w*j1),Q2-4*w*(e2-w*j2),Q3-4*w*(e3-w*j3)]
wt=[2,3,3,4,4,4,6,7,7]
def fold(P,k,e,n=1):
 total=O
 for j in range(k+n+1):
  u=int(P[j])
  for i in range(6):
   r=u%13;u//=13
   if r and j+3*i<=k+n:
    assert j+3*i>=k,(j,i,k,P)
    total+=r*e**i*z**(j+3*i-k)
 return [int(total[j])%13 for j in range(n+1)]
def value(X,n=1):
 return [fold(f,k,X[4],n) for f,k in zip(make(X),wt)]
def seed(l):
 d=10;e=9*pow(d,-9,13)%13
 gap=-(d+12)*(1-l)*pow(2*d,-1,13)%13
 c=(12*(1+l)-gap*pow(1-l,-1,13))%13
 a=(c+gap)%13
 T,J={3:(12,6),9:(9,11)}[l]
 h=T*pow(2*e*d**3,-1,13)%13
 g=J*pow((1-d)**6,-1,13)%13
 L4=-9*d**10*e%13;L2=-(6*d+8)*d**10*e%13
 w=L4*(2*L2+4*L4)*pow(-4*d**13,-1,13)%13
 return [a,c,l,d,e,h,g,w]
def check(l):
 X=[I*y for y in seed(l)]
 V=value(X)
 assert all(r[0]==0 for r in V)
 rhs=[r[1]for r in V]
 rows=[]
 for i in range(8):
  Y=X[:];Y[i]+=z
  rows.append([(r[1]-b)%13 for r,b in zip(value(Y),rhs)])
 J=nmod_mat(rows,13)
 D=nmod_mat(rows+[rhs],13)
 print(l,seed(l),J.rank(),D.rank(),D.det(),rhs)
 assert J.rank()==8 and D.rank()==9
 assert int(D.det())=={3:10,9:9}[l]
 # Different direction and parameter lift to test the affine expansion.
 for u in (1,2,9):
  row=[(u+i*i+3*i)%13 for i in range(8)]
  Z=[x+z*y+13*(u+1)for x,y in zip(X,row)]
  test=value(Z)
  assert all(r[0]==0 and r[1]==(rhs[i]+sum(row[j]*int(J[j,i])for j in range(8)))%13 for i,r in enumerate(test))
 return J,rhs

if __name__=='__main__':
 for l in (3,9):check(l)

