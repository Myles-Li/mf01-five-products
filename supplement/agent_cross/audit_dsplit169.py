"""Independent audit, no imports from the project. Formal Laurent rows and moment columns."""
from flint import ctx,nmod_poly,nmod_mat,fmpq_mpoly_ctx,nmod_mpoly_ctx
from math import comb
from functools import reduce
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
def v(j):return nmod_poly([j%13],13)
t=nmod_poly([0,1],13);I=v(1);o=v(0)
def red(p,n=15):return p.truncate(n)
def conv(A,B,j):
 return red(sum((A[i]*B[j-i]for i in range(max(0,j+1-len(B)),min(j+1,len(A)))),o))
def mul(A,B):return [conv(A,B,j)for j in range(len(A)+len(B)-1)]
def power(X,n):return reduce(mul,[X]*n,[I])
def root(A,d):
 S=[I]
 for i in range(1,d+1):S.append(red((A[i]if i<len(A)else o)-conv(S,S,i))/2)
 return S
def tangent(S,U):
 L=[o]
 for i in range(1,len(S)):L.append(red((U[i]/2 if i<len(U)else o)-conv(S,L,i)))
 return L
def loc():
 w=(1-9*t)**13*(1+4*t*t+2*t**3)
 p=[t*t*(1-9*t)**13,t**3*(1-9*t)**13,-t**4*(1-9*t)**12,12*t**5*(1-9*t)**11,-66*t**6*(1-9*t)**10]
 return w,p
def local():
 w,p=loc()
 arr=lambda F:[v(int(F[j]))for j in range(14)]
 h=root(arr(w),13);d=root(h,13)
 M=[]
 for e in p:
  dh=tangent(h,arr(e));dd=tangent(d,dh)
  M.append([int(pol[0])for pol in [dd[5],*dh[9:14],dd[6],dh[2],dh[3],dd[2],dd[3]]])
 M=nmod_mat(M,13).transpose()
 for j in [3,4]:
  a=nmod_mat([q[:j]for q in M.tolist()[:j]],13)
  b=nmod_mat([[-q[j]]for q in M.tolist()[:j]],13)
  u=[int(v)for v in (a.inv()*b).entries()]
  r=[int(f)for f in (M*nmod_mat(5,1,u+[1]+[0]*(4-j),13)).entries()]
  print('moment',j-2,'det',a.det(),'coefficients',u,r)
  assert u==([11,10,7]if j==3 else [0,4,8,7])
  assert r==([0,0,0,6,6,4,6,12,5,6,9] if j==3 else [0,0,0,0,6,8,9,0,2,0,1])
def side(W,s):
 # descending y powers of (y-s)^16 W(st/(y-s))
 a=[o]*17
 for j in range(15):
  h=t**j*int(W[j])*s**j
  for i in range(17-j):a[i+j]+=h*comb(16-j,i)*(-s)**i
 return a
def full():
 W,p=loc()
 P=mul(side(W,1),side(W,-1))
 cols=[mul(side(W,1),side(w,-1))for w in p]
 # The exceptional negative-end term + t^11 F P_{-13} and the additive g term.
 F=[o]*33;g=[o]*33
 for i,l in enumerate(mul(power([I,-I],16),power([I,I],3))):F[13+i]=l*t**11
 g[19]=t**11
 cols.extend([F,g])
 S=root(P,23);B=root(S,9)
 # At t^0..t^12 the symmetric base has G=0 in characteristic 13.
 assert not any(red(conv(S[:17],S[:17],i)-P[i],13) for i in range(33))
 out=[]
 for V in cols:
  s=tangent(S,V);b=tangent(B,s)
  # Full long division of the differential G by B. Dropped B derivative times G
  # starts strictly above t^14, since each variation is positive order.
  G=[2*conv(S[:17],s[:17],j)-V[j]for j in range(33)]
  assert not any(G[:17])
  L={}
  for j in range(17,25):
   k=24-j;A=G[j];L[k]=A
   for i in range(9):G[j+i]=red(G[j+i]-B[i]*A)
  res=lambda k:sum((-1)**(k-i)*comb(k,i)*s[17+2*i]for i in range(k+1))
  rows=[b[9],res(0),res(1),res(2),G[25],L[1],G[27],G[29],res(3)]
  inds=[5,9,10,11,11,9,11,11,11]
  assert not any(v.truncate(k)for v,k in zip(rows,inds))
  out.append([v.right_shift(k)for v,k in zip(rows,inds)])
 # Case I: force I1=1. Case II: force I2=1, F=0.
 for j,ind in [(3,[0,1,2,5,6]),(4,[0,1,2,3,6])]:
  a=nmod_mat([[int(out[i][k][0])for i in ind]for k in range(5)],13)
  print('base determinant',j-2,a.det())
  mask=[o]*7;mask[j]=I
  def vis(k):return red(sum(h*v[k]for h,v in zip(mask,out)),4)
  for n in range(4):
   rhs=nmod_mat([[-int(vis(k)[n])]for k in range(5)],13)
   dy=a.inv()*rhs
   for i,z in zip(ind,dy.entries()):mask[i]+=t**n*int(z)
  assert not any(vis(k)for k in range(5))
  if j==3:
   assert (int(mask[5][0]),int(mask[6][0]))==(1,11)
   assert vis(5).truncate(3)==11*t*t and int(vis(6)[0])==int(vis(7)[0])==4
  else:
   assert mask[6].truncate(3)==6*t*t
   assert vis(5)==6*t**3 and vis(6).truncate(3)==vis(7).truncate(3)==t*t
  print('formal corrections',mask)
  print('L1/t9, E5/t11, E3/t11, resY3/t11',*[vis(k)for k in range(5,9)])
if __name__=='__main__':local();full()


def single():
 U=fmpq_mpoly_ctx.get(('a','r','z'))
 a,r,z=U.gens()
 Q=nmod_mpoly_ctx.get(('a','r','z'),13)
 A,R,Z=Q.gens()
 def cv(p):
  return Q.from_dict({m:int(q.p)*pow(int(q.q),-1,13)%13 for m,q in p.to_dict().items()})
 def w(p,k):
  return U.from_dict({(i,j,0):q for (i,j,n),q in p.to_dict().items() if n==k})
 m=(3*a-2)/16
 P=(1-m*z)**13*(1+(a-m)*z)*((1+(a-1-m)*z)**2+r*z*z)
 # binomial expansion through z^12, P-1 starts in z^2
 H=D=L=a**0;h=d=a**0
 for j in range(1,7):
  L=(L*(P-1))%(z**13)
  h=h*(3-2*j)/(2*j);d=d*(5-4*j)/(4*j)
  H+=h*L;D+=d*L
 first=lambda k:cv(w(H,k).subs({'r':0})/13)
 slope=lambda k:cv(w(H,k).derivative(1).subs({'r':0}))
 assert slope(9)==7
 r0=-first(9)/7
 J=first(10)+r0*slope(10);K=first(11)+r0*slope(11)
 assert r0==3*A**8*(A-6)
 assert J==-2*A**8*(A**2+5*A-2)
 assert K==-3*A**8*(A-1)**3
 assert J.derivative(0)==6*A**7*(A-1)**2
 assert (K-3*J/4)%(A**10)==7*A**9/4
 assert cv(w(D,5).subs({'r':0}))==5
 assert cv(w(D,6).subs({'r':0}))==8
 print('h9 derivative 7, d5/d6, K - 3J/4, R0/13',r0)
 # Endpoint formula with freely varying centroid and local coefficients.
 B=r
 W=(1-a*z)**13*(1+13*a*z+(B+91*a*a)*z**2+(1+13*a*B+455*a**3)*z**3)
 assert W.derivative(0)==-13*z**4*(1-a*z)**12*(560*a**3+14*B*a+1)
 # Hold b=1 in the preceding test; verify its coefficient separately.
 assert ((1-a*z)**13*z**3).derivative(0)==-13*z**4*(1-a*z)**12
def residues():
 h=7; # inverse 2 mod 13
 for p in (1,2):
  if p==1:hh=-h%13;F=1;G=11;k=6
  else:hh=8;F=0;G=6;k=-5*6
  assert (2*hh-20*G)%13==0
  u=(-6*hh+45*G)%13
  v0=(6*hh-36*G)%13
  assert u==v0 and u
  if p==1:
   assert (-2**10*k-45*2**8*hh+3*G)%13==0
   l=(-2*(-11*2**10*hh+15*h*G))%13
  else:
   assert (-2**10*k-10*2**9*6)%13==0
   l=2**12*6%13
  print('residue reconstruction L1,E5,E3',l,u,v0)
if __name__=='__main__':single();residues()
