"""Deflated local system at the separated square, using r^8 = -13.
Here u=r^2, w=rho^2, s=rho/r and k=eps/u.
"""
from math import comb
from fractions import Fraction
from flint import nmod_poly,nmod_mat
if not __debug__:raise RuntimeError("enable assertions")
m=13**8
r=nmod_poly([0,1],m)
I=r**0
o=r*0
M=r**8+13
u=r*r

def red(f):return f%M
def coeff(f,j):
 a,b=divmod(j,8)
 return int(red(f)[b])//((-13)**a)%13
def unitinv(f):
 t=I*pow(coeff(f,0),-1,13)
 for i in range(7):t=red(t*(2-t*f))
 assert red(t*f)==I
 return t
def divide(f,j):
 v=list(red(f).coeffs())+[0]*8
 assert all(int(y)%13==0 for y in v[:j])
 return nmod_poly([int(a) for a in v[j:8]]+[-int(a)//13%m for a in v[:j]],m)
def prod(f,g):
    t=[o]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            t[i+j]+=x*y
    return [z%M for z in t]

def add(f,g,k=1):
    return [((a if i<len(f) else o)+(g[i] if i<len(g) else o)*k)%M
            for i,a in enumerate(list(f)+[o]*max(0,len(g)-len(f)))]

def linpow(b,d):
    t=[I]
    for i in range(d):t=prod(t,[b,I])
    return t


sqs=[Fraction(1)]
for k in range(8):sqs.append(sqs[-1]*Fraction(1-2*k,2*k+2))
def num(f):return int(f.numerator*pow(f.denominator,-1,m)%m)
def scale(p,g):return [red(x*g)for x in p]
def evaluate(v,s,deep=False):
 # U0..13,d0..2,b4,b5,gamma,H,k,a
 U=v[:14]
 d=v[14:17];b,c,g,H,k,a=v[17:]
 y=-H-1
 rho=red(r*s);w=red(rho**2)
 eps=red(u*k);z=red(eps**13)
 powx=[ [I] ]
 for i in range(16):powx.append(prod(powx[-1],[-H,I]))
 Y=[ [I] ]
 for i in range(16):Y.append(prod(Y[-1],[y,I]))
 A=[]
 for i in range(9):
  A=add(A,Y[8-i],num(sqs[i])*red(eps**i))
 A=prod(powx[6],A)
 d1=red(-w*A[13]);d0=red(I-d1*A[13]-w*A[12])
 D=[d0,d1,w]
 W0=prod(A,D)
 W=add(W0,U,z)
 # exact normalized defect
 V=[]
 ik=unitinv(k)
 for i in range(9,17):
  l=sum(sqs[j]*sqs[i-j]for j in range(i-8,9))
  h=-num(l/13)*u**(i-9)*ik**(13-i) if i<13 else num(l)*eps**(i-13)
  V=add(V,Y[16-i],red(h))
 R=prod(prod(powx[12],V),prod(D,D))
 R=add(R,prod(add(scale(W0,2),U,z),U))
 T=prod(prod(add(scale(D,2),d,z),d),[y+eps,I])
 T[4]+=b;T[5]+=c
 R=add(R,prod(prod(powx[12],Y[15]),T),-1)
 P=[]
 for j in range(15):P=add(P,powx[12] if not j else prod(powx[12],powx[j]),num(Fraction(26*(-1)**j*comb(14,j),12+j)))
 R=add(R,P,g)
 S=[I,o,I,w*rho*a]+[red(W[i]*rho**(14-i))for i in range(12,2,-1)]
 B=[I]
 for i in range(1,9):B.append(red((S[i]-sum(B[j]*B[i-j]for j in range(1,i)))/2))
 J=add(prod(B,B),S,-1)
 def div3(f):return red(divide(f,3)*unitinv(s)**3)
 h9=red(w*R[7]-B[2]*R[9]-div3(B[3])*w*R[10]+div3(2*B[2]*B[3]-B[5])*R[12])
 out=R[14:33]+[R[13],R[11],red(W[13]-w*a),div3(J[9]),h9]
 if deep:
  G=[red(R[12-j]*rho**j)for j in range(13)]
  G[1]=o
  Q=[]
  for i in range(4):Q.append(red(G[i]-sum(Q[j]*B[i-j]for j in range(i))))
  V=add(G,prod(B,Q),-1)[4:]
  def pi(Y):return [red(Y[j]-Y[0]*B[j])for j in [2,3,5]]
  rows=list(zip([J[10],J[11],J[13]],pi(V),pi(prod(Q,Q))))
  return [[red(x)if not j else div3(x) for x in row]for j,row in enumerate(rows)]
 assert len(out)==24
 return out
def diff(v,s,idx,base=None):
 # increments by 13
 base=base or evaluate(v,s)
 w=v.copy()
 if idx==23:x=s+13
 else:
  x=s;w[idx]+=13
 return [int(((f-g)%M)[0])//13%13 for f,g in zip(evaluate(w,x),base)]
def mat(v,s,n):
 f=evaluate(v,s)
 return nmod_mat([diff(v,s,j,f)[:n]for j in range(n)],13).transpose()
def seed():
 v=[o]*19+[8*I,5*I,6*I,o]
 f=evaluate(v,I)
 N=mat(v,I,19)
 q=N.inv()*nmod_mat(19,1,[coeff(x,0)for x in f[:19]],13)
 for j,c in enumerate(q.entries()):v[j]-=int(c)*I
 for a in range(13):
  v[-1]=a*I
  f=evaluate(v,I)
  if not coeff(f[-2],0):break
 assert a==2
 assert not any(coeff(x,0)for x in f)
 return v

def solve(n):
 v=seed()
 J=mat(v,I,23)
 assert int(J.det())==1
 N=J.inv()
 s=I
 def step(v,s,j):
  E=evaluate(v,s)
  q=N*nmod_mat(23,1,[coeff(x,2*j)for x in E[:23]],13)
  w=[red(x-u**j*int(c))for x,c in zip(v,q.entries())]
  D=evaluate(w,s)
  assert not any(coeff(x,2*j)for x in D[:23])
  return w,coeff(D[23],2*j)
 for j in range(1,n+1):
  w,c=step(v,s,j)
  if j==1:
   assert [step(v,I*i,j)[1]for i in (1,2,3)]==[0,12,6]
   assert not c
  else:
   h=step(v,s+u**(j-1),j)[1]
   assert (h-c)%13==8
   if c:
    s=red(s-(c*5%13)*u**(j-1))
    w,c=step(v,s,j)
    assert not c
  v=w
 f=evaluate(v,s)
 assert not any(coeff(x,j)for j in range(2*n+1)for x in f)
 A=[[int(x[j])%13 for j in (0,2,4,6)]for x in [s]+v[19:]]
 assert A==[[1,11,10,6],[8,2,5,7],[5,7,11,7],[6,11,12,7],[2,12,10,12]]
 print("solution to third order",A)
 return evaluate(v,s,True)
def conic(n):
 A=solve(n)
 def row(i,w):
  j,e,q=A[i]
  return red(4*w*w*j-4*w*e+q)
 assert [i for i in range(13)if not coeff(row(0,I*i),0)]==[7,12]
 for i in (7,12):
  w=I*i
  if coeff(row(0,w),0):continue
  assert [coeff(row(a,w),0)for a in range(3)]==([0,7,10]if i==7 else [0,0,0])
  if coeff(row(1,w),0):continue
  for j in range(1,n):
   x=coeff(row(0,w),2*j)
   y=coeff(row(0,w+u**j),2*j)
   w=red(w-x*pow(y-x,-1,13)*u**j)
   vals=[coeff(row(a,w),2*j) for a in range(3)]
   print("order",j,vals)
   assert vals==([0,0,0]if j==1 else [0,3,0])
   if j==2:
    assert [int(w[t])%13 for t in (0,2,4)]==[12,12,5]
    break

if __name__=="__main__":conic(4)

