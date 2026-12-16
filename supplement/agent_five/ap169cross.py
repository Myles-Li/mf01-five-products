"""Independent formal check: full first variation determinants, no AP imports."""
from flint import ctx
ctx.threads=1
if not __debug__:raise RuntimeError("assertions required")
from math import comb
from flint import nmod_poly as P
p=13;t=P([0,1],p);I=t**0;o=I*0
def Y(k,a=0):
 B=[o]*33
 for j in range(k+1):B[32-2*j-a]=comb(k,j)*(-t*t)**(k-j)
 return B
def scale(v,B):return [q*v for q in B]
def add(*B):return [sum(r,o)for r in zip(*B)]
v=I-120*t**4
L0=add(Y(16),scale(v,Y(14)))
def conv(X,Y,k):
 return sum((X[i]*Y[k-i]for i in range(max(0,k+1-len(Y)),min(len(X),k+1))),o)
def sqrt(U,N):
 R=[I]
 for i in range(1,N+1):R.append((U[i]-conv(R,R,i))/2)
 return R
def divide(A,B):
 Q=[]
 for j,a in enumerate(A):
  Q.append(a-conv(B,Q,j))
 return Q
S=sqrt(L0,16); B=sqrt(S,8)
L=divide([conv(S,S,k)-L0[k]for k in range(20,25)],B)
def col(Z,w):
 s=divide(scale(I/2,Z[:17]),S)
 b=divide(scale(I/2,s[:9]),B)
 F=[2*conv(S,s,k)-Z[k]-conv(L,b,k-20)for k in range(30)]
 u=divide(F[20:24],B)
 R=[F[k]-conv(B,u,k-20)for k in range(30)]
 def q(i):
  J=2*conv(B,b,16-i)-s[16-i]
  E=R[32-i]-R[24]*B[8-i]
  W=2*(conv(L[:4],u,8-i)-L[0]*u[0]*B[8-i])-L[0]**2*b[8-i]
  return 4*w*w*J-4*w*E+W
 return [2*conv(B,b,9)-s[9],R[17],R[19],u[1],R[25],q(5),q(3)]
G=[o]*33
for j in range(13):
 n=25-2*j
 r=25*comb(12,j)*(-1)**j
 if n==13:r=(r-25)//13
 else:r=r*pow(n,-1,p)
 G[32-n]=r*t**(2*j)
N=[o]*33
for j in range(7):N[13+j]=L0[j]
Z=[scale(t**3,Y(14,1)),scale(t**5,Y(13,1)),scale(t**5,Y(11,1)),scale(t**9,Y(9,1)),scale(t**3,G),scale(t**7,Y(0,13)),scale(t**13,N)]
def det(A):
 D={0:I}
 for row in A:
  out={}
  for mask,q in D.items():
   for j,f in enumerate(row):
    if mask>>j&1:continue
    key=mask|(1<<j)
    out[key]=out.get(key,o)+(-1)**((mask>>(j+1)).bit_count())*f*q
  D=out
 return list(D.values())[0]
for w in [-5,-6]:
 M=[col(r,w*v**4)for r in Z]
 M0=[r[:6]for j,r in enumerate(M) if j!=3]
 D=det(M); A=det(M0)
 def lead(p):return next((k,int(p[k]))for k in range(p.degree()+1)if int(p[k]))
 assert lead(D)==(55,8 if w==-5 else 9)
 assert lead(A)==(42,3 if w==-5 else 10)
 C=sum((-1)**i*comb(14,i)*comb(14-i,5-i)for i in range(2,6))
 assert C==13*616
 assert 10*3**2+80*3+32==362
 value=(-616*362*lead(D)[1]*pow(lead(A)[1],-1,13))%13
 assert value==(5 if w==-5 else 9)
 print("Fifth order",w,lead(D),lead(A),value)
def simple_chart():
 global L0,S,B,L
 y=o
 for j in range(6):
  y=(-(7*t*t+y**3)/2).truncate(44)
 L0=[I,o,y,o,I,o,t*t]+[o]*26
 S=sqrt(L0,16); B=sqrt(S,8)
 L=divide([conv(S,S,k)-L0[k]for k in range(20,25)],B)
 def unit(k):
  c=[o]*33
  c[k]=I
  return c
 H=[o]*33
 for k in range(7):H[13+k]=L0[k]
 H[19]+=t*t
 def lead(y):return next(((k,int(y[k]))for k in range(42)if int(y[k])),None)
 for case,k in [(1,H),(2,unit(13))]:
  A=[unit(3),unit(5),unit(9),k,unit(7),unit(11)]
  for w0 in (-5,-6):
   def pair(w):
    F=[col(u,w)for u in A]
    return [det([r[:5]+[r[k]]for r in F])for k in (5,6)]
   n=6+4*case
   f=pair(w0+o);g=pair(w0+t**4)
   c=[int(x[n+2*j]) for j,x in enumerate(f)]
   d=[(int(x[n+2*j])-c[j])%13 for j,x in enumerate(g)]
   be=-c[0]*pow(d[0],-1,13)%13
   assert (c[1]+be*d[1])%13==0
   h=pair(w0+be*t**4)
   e=[int(x[n+4+2*j]) for j,x in enumerate(h)]
   assert (e[0]*d[1]-e[1]*d[0])%13==8
   assert be=={(1,-5):7,(2,-5):12,(1,-6):1,(2,-6):5}[case,w0]
   print(case,w0,be,e,d,(e[0]*d[1]-e[1]*d[0])%13)
simple_chart()
