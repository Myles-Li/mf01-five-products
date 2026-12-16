"""Ordinary chart k=1 over F13. Use a formal X for u and two or three rows for powers of lambda."""
from flint import nmod_poly
if not __debug__:raise RuntimeError("enable assertions")
p=13
def inv(a):return pow(int(a)%13,-1,13)
def cf(a,i):return int(a[i]) if 0<=i<len(a) else 0
def conv(a,b,i):return sum(cf(a,t)*cf(b,i-t)for t in range(i+1))%p
def mul(a,b,n):return [conv(a,b,i)for i in range(n+1)]
def root(a,n):
 assert a[0]==1
 b=[1]
 for i in range(1,n+1):b.append((cf(a,i)-conv(b,b,i))*7%p)
 return b
def chi(H,B,D):
 V=mul(mul(B,B,7),B,7)
 return [(2*(3-n)*H[n]+sum((n-2*i-6)*D[i]*V[n-i] for i in range(1,min(5,n)+1)))%p for n in range(8)]
def params(H,B,r):
 # D=R/B through order 6. Solve the three linear equations at 5,6,7.
 c=B[1]*7%p
 D=[0,r,c*r%p,0,0,0,0]
 F=chi(H,B,D)
 V=mul(mul(B,B,7),B,7)
 A=[[(n-2*i-6)*V[n-i]%p for i in (3,4,5)]+[-F[n]%p]for n in (5,6,7)]
 for i in range(3):
  j=next((j for j in range(i,3)if A[j][i]),None)
  if j is None:raise ValueError('singular: use independent substitution')
  A[j],A[i]=A[i],A[j]
  A[i]=[x*inv(A[i][i])%p for x in A[i]]
  for j in range(3):
   if i!=j:A[j]=[(a-A[j][i]*b)%p for a,b in zip(A[j],A[i])]
 D[3:6]=[row[-1]for row in A]
 assert not any(chi(H,B,D)[5:])
 return D
def project(W,D,v):
 # Constant v enters H only from order 13, since 19 > 14.
 H=root(W,14)
 for i in (13,14):H[i]=(H[i]-7*v*H[i-13])%p
 B=root(H,8)
 c=B[1]*7%p
 F=chi(H,B,D)
 assert not any(F[5:])
 pre=mul(B,D,10)
 R=pre[:7]+[0]
 for n in range(8,15):
  m=(6-n)*cf(W,n)-conv(H,F,n)
  m+=sum((7+n-2*i)*cf(W,n-i)*R[i] for i in range(1,n))
  R.append(m*inv(n-7)%p)
 shift=-R[14]*inv(W[7])%p
 R=[(x+shift*cf(W,i-7))%p for i,x in enumerate(R)]
 assert R[14]==0 and not any(R[:1])
 # Check all coefficients of the original differential equality through 14.
 for n in range(15):
  assert (conv(H,F,n)-(6-n)*cf(W,n)-sum((7+n-2*i)*cf(W,n-i)*R[i]for i in range(1,n+1)))%p==0
 J=[(conv(B,B,i)-H[i])%p for i in range(14)]
 T=[(R[i]-pre[i])%p for i in range(11)]
 M=D[1:5]
 Q=[(conv(M,M,i)-M[0]**2*B[i])%p for i in range(6)]
 def pi(a,n):return [a[n],a[n+1],(a[n+3]-c*a[n+2])%p]
 return pi(J,10),pi(T,7),pi(Q,2)
def setup(W):
 assert len(W)==8 and W[0]==1 and W[7]%p
 H=root(W,14);B=root(H,8)
 C=(1,W[1]%p,(W[3]-7*B[1]*W[2])%p)
 # Generate the two lambda-linear rows and the lambda-quadratic row.
 d0=params(H,B,0);d1=params(H,B,1)
 d2=[(2*x-y)%p for x,y in zip(d1,d0)]
 a,b,d=[project(W,t,0)for t in (d0,d1,d2)]
 x=nmod_poly([0,1],p)
 Y=[]
 for i in range(3):
  j=a[0][i];m=a[1][i];n=b[1][i]-m
  q0=a[2][i];q2=7*(d[2][i]+q0-2*b[2][i])%p;q1=(b[2][i]-q0-q2)%p
  Y.append((x*x*q2-2*n*x+j,x*q1-2*m,x*0+q0))
 assert Y[0][2]==Y[1][2]==0
 A,B1,_=[Y[1][i]-C[1]*Y[0][i]for i in range(3)]
 G=[Y[2][i]-C[2]*Y[0][i]for i in range(3)]
 K,L,M=[W[7]*Y[0][i]+2*x*G[i]for i in range(3)]
 eliminant=K*B1**2-L*A*B1+M*A**2
 assert eliminant.degree()<=5
 return Y,A,B1,G,K,L,M,eliminant
def evaluate(row,u,t):return sum(int(f(u))*pow(t,i,p) for i,f in enumerate(row))%p
def audit():
 from random import Random
 gen=Random(18013)
 tests=hits=lost=singular=0
 for rep in range(45):
  W=[1]+[gen.randrange(p)for _ in range(6)]+[gen.randrange(1,p)]
  H=root(W,14);B=root(H,8)
  C=(1,W[1],(W[3]-7*B[1]*W[2])%p)
  try:Y,A,B1,G,K,L,M,Z=setup(W)
  except ValueError:
   singular+=1;continue
  for r in range(13):
   D=params(H,B,r)
   v=gen.randrange(1,13)
   j,b,q=project(W,D,v)
   for t in range(1,13):
    u=t*r%p
    rows=[(j[i]-2*t*b[i]+t*t*q[i])%p for i in range(3)]
    expect=[(evaluate(Y[i],u,t)-v*u*inv(W[7])*C[i]+(7*v if i==2 else 0))%p for i in range(3)]
    assert rows==expect
    assert (rows[1]-C[1]*rows[0])%p==evaluate([A,B1],u,t)
    assert (rows[2]-C[2]*rows[0]-7*v)%p==evaluate(G,u,t)
    assert (W[7]*rows[0]+2*u*(rows[2]-C[2]*rows[0]))%p==evaluate([K,L,M],u,t)
    tests+=1
    if u and not evaluate([A,B1],u,t) and not evaluate([K,L,M],u,t):
     assert not Z(u)
     if not B1(u):lost+=1
     v0=-2*evaluate(G,u,t)%p
     j0,b0,q0=project(W,D,v0)
     assert all((j0[i]-2*t*b0[i]+t*t*q0[i])%p==0 for i in range(3))
     hits+=1
 print("Synthetic coefficient checks",tests,"consistent at recovered v",hits,"zero linear coefficient",lost,"singular matrices skipped",singular)
def old_point():
 from audit_ordinary27_quad import build,check1
 a,b,c,d,e,g=check1()
 W=mul([1,a,b,c,d,e],[1,-2,1],7);W[6]=(W[6]+g)%p
 L,j,t,q=build(1,[a,b,c,d,e,g]);H=root(W,16);B=root(H,8)
 P=mul(W,[1]+[0]*12+[-1],32)
 P[19]=(P[19]-g)%p;H=root(P,16)
 R=[(conv(H,H,19+i)-P[19+i])*inv(g)%p for i in range(7)]
 D=[]
 for i in range(7):D.append((R[i]-conv(B,D,i))%p)
 assert D[1]==0 and D[6]==0 and not any(chi(H,B,D)[5:])
 try:params(H,B,0)
 except ValueError:pass
 else:raise AssertionError("the excluded point must be singular")
 j0,b0,q0=project(W,D,1)
 assert j0==j and [(g*x)%p for x in b0]==t and [(g*g*x)%p for x in q0]==q
 print("Direct recurrence agrees with long division at the rejected point")
if __name__=='__main__':
 old_point()
 audit()
