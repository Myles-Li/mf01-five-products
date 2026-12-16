"""Independent linear and scale-sensitive checks for MF-01 finite square proof."""
import os,ctypes
from math import comb
from flint import fmpq_poly as fp,fmpq as Q,fmpq_mat as Mat,ctx
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
ctx.threads=1
if not __debug__:raise RuntimeError()
x=fp([0,1]);Y=x*x-1
def col(P):
 G=P%(Y**8)
 L,R=divmod(fp([G[i]for i in range(13)]),Y**4)
 return [G[15],G[14],G[13],L[3],R[7]],L,R
def P(s,i):return -2*(Y**16//(s*x-1)**i)
M=[P(1,9),P(-1,9),P(1,10),P(1,11),x**13]
A=Mat([col(m)[0]for m in M]).transpose()
def red(v):return int(v.p)*pow(int(v.q),-1,13)%13
assert red(A.det())==8
print('five-column determinant',A.det(),red(A.det()))
sol=[]
for f in (P(-1,10),P(-1,11),P(1,12),P(-1,12),(x**13+1)*Y**3):
 h=(-A.inv()*Mat([col(f)[0]]).transpose()).entries()
 F,L,R=col(f+sum((m*g for m,g in zip(M,h)),0*x))
 assert not any(F)
 sol.append((h,L,R))
 print(h,L,list(map(red,h)),[red(L[i])for i in (4,3,2,1,0)],[red(R[i])for i in (6,5,3)])
assert sol[0][0]==[-5,-5,1,0,0] and sol[0][1]==-2048*Y**2
assert sol[1][0]==[-11,-11,0,1,0] and sol[1][1][1]==0
assert [list(map(red,h))for h,L,R in sol[2:]]==[[3,3,7,8,0],[9,9,6,5,0],[5,3,6,6,11]]
assert [red(sol[-1][1][i])for i in (4,3,2,1,0)]==[0,0,10,2,3]
assert [red(sol[-1][2][i])for i in (6,5,3)]==[1,9,9]
assert all(not R for _,_,R in sol[:-1])
def bn(q,n):
 r=Q(1)
 for i in range(n):
  r=r*(q-i)/(i+1)
 return r
def conv(A,B,n):
 return [sum((A[k]*B[i-k]for k in range(max(0,i+1-len(B)),min(i+1,len(A)))),0*x)for i in range(n+1)]
def hp(z,n,q):
 t=[1+0*x]+[0*x]*n
 out=t[:]
 for i in range(1,n+1):
  t=conv(t,z,n)
  for k in range(i,n+1):out[k]+=bn(q,i)*t[k]
 return out
def mod(f,m=13):
 return [int(v.p)*pow(int(v.q),-1,m)%m for v in list(f)]
K=conv([(-1)**i*comb(7,i)for i in range(8)],hp([0,14,x+102],13,Q(1,2)),13)
for i in (9,10,11,12,13):print('neg',i,mod(K[i],2197))
assert mod(K[11]-(1+4*x)*K[9],2197)==[1183,169,234,2054,1066,1105]
print('neg diff',mod(K[11]-(1+4*x)*K[9],2197))
def W0(a,b,c):
 return conv([comb(13,i)*(-a)**i for i in range(14)],[1,13*a,b+91*a**2,c+13*a*b+455*a**3],16)
def roots(a,b,c):
 W=W0(a,b,c);W[0]-=1
 return hp(W,14,Q(1,2)),hp(W,14,Q(1,4))
H,D=roots(x,1,0)
assert mod((D[5]+H[9]/10)/13)==[0,0,0,4,0,0,0,11,0,7]
assert mod((H[11]-H[9]/10)/13)==[0,0,0,11,0,1,0,7,0,2,0,10]
print('phi',mod((D[5]+H[9]/10)/13),'psi',mod((H[11]-H[9]/10)/13))
H,D=roots(x,-3,2)
assert mod((H[11]-(x+1)*H[10]+x*H[9])/13)==mod(-(x+2)**9*(x*x+x+2))
assert mod((H[12]-(x+1)*H[11]+x*H[10])/13)==mod(10*(x-1)*(x+2)**9*(x*x+7))
print("z",mod((H[11]-(x+1)*H[10]+x*H[9])/13),"v",mod((H[12]-(x+1)*H[11]+x*H[10])/13))
H,D=roots(x,0,0)
assert [red(f(1)/13) for f in (H[9],H[10],H[11],H[12],D[5],D[6])]==[5,11,10,7,11,7]
print("pure", [red(f(1)/13)for f in (H[9],H[10],H[11],H[12],D[5],D[6])])
def act(n):
 return [Q(0)]*n+[Q(1)]
def power(m,n):
 return [(-1)**i*comb(m,i)for i in range(n+1)]
def shift_deriv():
 A=W0(1,-3,2);A[0]-=1
 h=hp(A,13,Q(-1,2));d=hp(A,7,Q(-3,4))
 cols=[]
 for D in (act(2),act(3),[0]*4+power(12,12),[0]*5+[Q(-12)*v for v in power(11,11)],[0]*6+[Q(132)*v for v in power(10,10)]):
  H=conv(D,h,13);D0=conv(D,d,7)
  cols.append([H[9][0]/2,H[10][0]/2,D0[5][0]/4,H[11][0]/2,D0[6][0]/4,H[12][0]/2,D0[7][0]/4,H[13][0]/2])
 V=Mat([r[:3]for r in cols[:3]]).transpose()
 print('derivative pivot',red(V.det()))
 for col0,exp in zip(cols[-2:],[[7,8,8,4,3],[2,1,7,6,3]]):
  factors=(-V.inv()*Mat([col0[:3]]).transpose()).entries()
  arr=[red(v+sum((f*c[i]for f,c in zip(factors,cols)),Q(0)))for i,v in enumerate(col0)]
  print('same double root',arr)
  assert arr==[0,0,0]+exp
shift_deriv()
def correction_reference():
 def root_derivatives(q):
  R=hp([0,0,1],14,q)
  S=hp([0,0,1],14,q-1)
  return [S[k-3][0]*q*Q(7,8) if k%2 and k>=3 else v[0]for k,v in enumerate(R)]
 H=root_derivatives(Q(1,2));D=root_derivatives(Q(1,4))
 r3=H[13]+D[2]*H[11]+D[3]*H[10]+D[4]*H[9]
 r2=H[14]+D[2]*H[12]+D[4]*H[10]
 M=-8192*(H[11]+D[2]*H[9]+6*(H[12]+D[2]*H[10]))
 print("uniform",H[9],H[10],D[5],D[6],M,r3,r2)
 assert H[9]+5*H[10]==0 and D[5]+3*D[6]==0 and r3+7*r2==0 and M==2*(-2048)*H[10]*D[2]
correction_reference()

def diff_sensitivity():
 from flint import nmod_mpoly_ctx
 x,b=nmod_mpoly_ctx.get(('x','b'),13).gens()
 phi=sum(b**j for j in range(5))
 Y=x*x-1; I=Y**0;o=x*0
 C=11*b**3+2*b*b+b+11
 U=5*b**3+12*b*b+9
 V=10*b**3+11*b*b+10*b+11
 Z=8*b**3+8*b*b+12*b+12
 kap=2*b+7;chi=10*b+12
 L2=2*b+10; L1=4*b+9;L0=2*b+7
 z0=b*b+8*b+2;z1=12*b*b+11*b+1
 def blank():return [o]*17
 def prod(f,g):
  return [sum((f[j]*g[i-j]for j in range(i+1)),o)%phi for i in range(17)]
 def sub(f,g):
  return [(u-v)%phi for u,v in zip(f,g)]
 def floor_rt(f,q):
  s=blank();s[0]=q
  for i in range(1,17):
   rhs=(f[i]-sum((s[j]*s[i-j] for j in range(1,i)),o))%phi
   s[i]=rhs//(2*q)
  return s
 def coeff(f,sign,k):
  return sum((int(c)*comb(i,k)*sign**i*b**j for (i,j),c in f.terms()if i>=k),o)%phi
 def value(P):
  return ((coeff(P,-1,3)-coeff(P,-1,2))/2+(coeff(P,1,1)+coeff(P,-1,1))/8)%phi
 for probe in (0,1):
  P=blank();N=blank();L=blank()
  for i,v in [(0,I),(2,b),(3,C),(5,U),(7,V),(13,-Z),(15,-b*Z)]:
   P[i+i%2]+=v*(x-1)**(16-i)
  for i,v in [(0,I),(2,I),(3,9*I)]:N[i+i%2]+=v*(-x-1)**(16-i)
  N[6]+=chi*(-x-1)**13
  L[0]=9*Y**2;L[2]=kap*Y**2+L2*x*x+L1*x+L0;L[4]=z0-z1*(x+1)
  if probe:
   # Ordinary higher terms in the input and the quotient have no effect.
   for i in range(2,15):P[i+1+i%2]+=(1+b**(i%5))*(x-1)**(16-i)
   for i in range(3,13):N[i+6-3+i%2]+=(1+b**(i%5))*(-x-1)**(16-i)
   L[3]=(x+1)**2*(x*x+b*x+2)
  T=prod(P,N)
  S=floor_rt(T,Y**8);B=floor_rt(S,Y**4)
  J=sub(prod(B,B),S)
  G=sub(prod(S,S),T)
  R=sub(G,[o]*10+prod(B,L)[:7])
  q=blank();q[0]=9*I;q[2]=kap
  if probe:q[3]=I
  U2=sub(prod(L,L),prod(B,prod(q,q)))
  print('diff',probe,[value(v[k])for v,k in [(J,8),(R,16),(U2,4)]])
  for f,n,w in [(J,8,3*b**3+11*b*b+10*b+5),(R,16,b**3+7*b*b+2*b+3),(U2,4,3*b**3+9*b*b+3)]:
   assert not any(value(v)for v in f[:n])
   assert value(f[n])==w
diff_sensitivity()

def zero_response():
 def powers(q,d):
  return sum((bn(q,j)*x**(d-2*j) for j in range(d//2+1)),0*x)
 S=powers(Q(1,2),8);B=powers(Q(1,4),4)
 G=S*S-x**16-x**14
 U=G//B
 def test(k):
  dS=powers(Q(-1,2),k-8)/2
  dB=powers(Q(-3,4),k-12)/4
  dG=2*S*dS-x**k
  dJ=2*B*dB-dS
  dU,dR=divmod(dG-dB*U,B)
  dQ=2*U*dU-2*U[2]*dU[2]*B-U[2]**2*dB
  return [dG[6],dJ[2],dR[2],dQ[2]]
 a,b=test(12),test(14)
 print('zero y12,y14',a,b)
 assert all(7*u+8*v==0 for u,v in zip(a,b))
 assert (a[2],b[2])==(Q(69,512),Q(-483,4096))
zero_response()
def final_checks():
 u=x
 R=u**2+u+8
 F=(8*((u+9)*(u+1)+(u+3)))%R
 assert F==8*(10*u+4)
 assert red(R((-4*pow(10,-1,13))%13))!=0
 assert pow(100*6**4,-1,13)*9%13==3 and 8*25%13==5
 print('collision and pure checks',mod(F))
final_checks()

