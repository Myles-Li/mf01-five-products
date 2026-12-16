"""The isolated regular cubic at a=3, including endpoint and quotient variation."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_poly as poly,nmod_mat
x=poly([0,1],13);Y=x-1;T=x+1;D=(x*x-1)*(x+3)
from math import comb
K=sum((-1)**(13-i)*(comb(13,i)//13)*x**(2*i) for i in range(1,13))*D**2%x**13
U=((-3+T**12)*(2*D).xgcd(x**13)[1])%x**13
R=(2*D*U+3-T**12)//x**13
assert 2*D*U==x**13*R-3+T**12
print(U,R,K,R(1),R.derivative()(1))
S=x**13*D
def root(f):
 A=[1]
 for i in range(1,9):
  A.append((f[16-i]-sum(A[j]*A[i-j]for j in range(1,i)))/2)
 return poly(A[::-1],13)
B=root(S); c=B[7]/2
def lo(f):return [f[6],f[5],f[3]-c*f[4]]
W=T**12;L,C=divmod(W,B);L=L-L[0]
A=D**2
Q=L*L-L[4]**2*B
print(B,L,C,lo(Q),lo(A))
def col(d,h,k):
 S1=x**13*d+U*h
 B1=S1//(2*B)
 c1=B1[7]/2
 G1=(h*(U*U)-k*K)%x**13
 l,f=divmod(G1-(W//B)*B1,B);l=l-l[0]
 E1=2*D*d+h*R+h*C
 Q1=2*L*l-2*L[4]*l[4]*B-L[4]**2*B1
 def mov(g,g1):
  u=lo(g1)
  u[2]-=c1*g[4]
  return u
 a,b,e=mov(A,E1)
 p,q,r=mov(Q,Q1)
 return [int(x)for x in [2*D.derivative()(1)*d(1)+h*(R.derivative()(1)-10),(2*B*B1-S1)[7],l[3]-c*l[4]-c1*L[4],f[7],q+Q[5]*a-b*Q[6]-A[5]*p,r+lo(Q)[2]*a-e*Q[6]-lo(A)[2]*p]]
A1=nmod_mat([col(x**i,0,0)for i in range(3)]+[col(0*x,1,0),col(0*x,0,1)],13).transpose()
print(A1,A1.rref())

assert R==2*x**2+9*x+4
assert lo(Q)==[6,10,7] and lo(A)==[1,6,12]
assert not C[7] and L[3]==c*L[4]
def high(H):
 l,r=divmod(H,B)
 return [int(l[3]-c*l[4]),int(r[7])]
assert high(K)==[11,9] and high(W)==[0,0]
j=lo(B*B-S)
assert j[2]-lo(A)[2]*j[0]==1
assert A1.rank()==5
assert A1.tolist()==[[3,3,3,3,0],[6,7,1,0,0],[0,0,9,12,2],[10,3,8,3,4],[5,8,9,9,6],[0,0,4,8,4]]

