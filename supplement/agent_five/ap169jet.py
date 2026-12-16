"""Dual root recurrence on the AP family, exact modulo 13^3."""
from flint import nmod_poly as Poly, nmod_mat,ctx
from math import comb
ctx.threads=1
p=13**3
t=Poly([0,1],p);o=t*0;I=t**0
def short(y):
 return y.truncate(19)
def conv(A,B,k):
 return short(sum((A[i]*B[k-i] for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),o))
def derivative(A,B,a,b,k):
 return conv(A,b,k)+conv(a,B,k)
def square(P,n):
 S=[I]
 for i in range(1,n+1):
  S.append(short(P[i]-conv(S,S,i))/2)
 return S
def diff(S,P):
 u=[o]
 for i in range(1,len(S)):
  u.append(short(P[i]/2-conv(S,u,i)))
 return u
def prep(P):
 S=square(P,16);B=square(S,8)
 G=[conv(S,S,i)-P[i] for i in range(30)]
 J=[conv(B,B,i)-S[i] for i in range(14)]
 L=[]
 for i in range(4):L.append(G[20+i]-conv(B,L,i))
 E=[G[24+i]-conv(B,L,4+i)for i in range(6)]
 Q=[conv(L,L,i)for i in range(6)]
 first=[J[10],E[2]-short(E[0]*B[2]),Q[2]-short(Q[0]*B[2])]
 def dy(u):
  ds=diff(S,u);db=diff(B,ds)
  dg=[2*conv(S,ds,i)-u[i]for i in range(30)]
  dj=[2*conv(B,db,i)-ds[i]for i in range(14)]
  dl=[]
  for i in range(4):dl.append(dg[20+i]-derivative(B,L,db,dl,i))
  de=[dg[24+i]-derivative(B,L,db,dl,4+i)for i in range(6)]
  dq=[2*conv(L,dl,i)for i in range(6)]
  return [dj[9],dg[17],dl[1],de[1],dg[19]]+[
       r for i in (3,5)for r in (dj[8+i],de[i]-short(E[0]*db[i]),dq[i]-short(Q[0]*db[i]))]
 return G[18],first,dy

def setup(Z,ev={}):
 # Z=(Zphys/t)^2
 A=[comb(13,j)*(-Z)**j*t**(2*j)for j in range(10)]
 B=[comb(12+j,j)*Z**j*t**(2*j)for j in range(4)]
 def base(y):
  b=[I,y,I,t*t]
  M=[conv(b,B,j)for j in range(4)]
  q=[o]*32
  for j in range(13):q[2*j]=conv(M,A,j)
  for i,v in ev.items():q[i]+=13*v*t**(i-4)
  return q
 y=8*t*t/7
 for i in range(6):
  P=base(y)
  r,first,dy=prep(P)
  y=short(y+r*128/35)
 assert not r
 def col(k):
  u=[o]*32
  u[k]=I
  if k==13:
   for j in (2,4,6):u[13+j]=P[j]
  return dy(u)
 C=[col(k)for k in [3,5,9,13]]
 A=[[r.right_shift(2) if j==0 else r for j,r in enumerate(row)]for row in zip(*C)]
 A=A[:4]
 def direct(U):
  u=[o]*32
  for k,q in U.items():u[k]+=q*t**(k-4)
  b=dy(u)
  # Gaussian elimination in truncated power series
  M=[r+[-v]for r,v in zip(A,b[:4])]
  for j in range(4):
   i=next(i for i in range(j,4) if int(M[i][j][0])%13)
   M[j],M[i]=M[i],M[j]
   inv=M[j][j].inverse_series_trunc(19)
   M[j]=[short(x*inv)for x in M[j]]
   for i in range(4):
    if i!=j:M[i]=[x-short(M[i][j]*y)for x,y in zip(M[i],M[j])]
  sol=[r[-1]for r in M]
  sol[0]=sol[0].right_shift(2)
  out=[short(x+sum((q*c for q,c in zip(sol,row)),o))for x,row in zip(b,zip(*C))]
  assert not any(v.truncate(16)for v in out[:4])
  return [sol[2],sol[3]]+out[4:]
 return first,direct
def evalq(q,w):return short(4*w*w*q[0]-4*w*q[1]+q[2])
def params(z,w0):
 first,ft=setup(z)
 def coef(f,j):return int(f[j])
 deriv=8*w0*coef(first[0],6)//13-4*coef(first[1],6)//13
 Y=evalq(first,w0)
 if deriv%13==0:return None
 assert not coef(Y,6)%169
 w1=(-coef(Y,6)//169*pow(deriv,-1,13))%13
 w2=(-coef(Y,10)//13*pow(deriv,-1,13))%13
 w=w0+13*w1+w2*t**4
 out=[]
 for k in (7,11,13,15,17):
  A=ft({k:1})
  Xf,Hf,Jf=A[:3]
  V=evalq(A[3:6],w)
  U=evalq(A[6:],w)
  assert not (coef(V,7)-(2*w0+11)*coef(Jf,7))%13
  assert not (coef(U,9)-9*coef(V,7))%13
  P=V-(2*w0+11)*Jf
  Q=U-9*V*t*t
  out.append([coef(P,7)//13%13,coef(P,11)%13,coef(Q,9)//13%13,coef(Q,13)%13])
 return w1,w2,[list(r)for r in zip(*out)]

if not __debug__:raise RuntimeError("assertions required")
def audit():
 for w0 in [-5,-6]:
  a,b=([3,10,3,3,0],[5,9,1,0,0])if w0==-5 else ([9,10,1,8,0],[9,11,7,0,0])
  for Z in range(8):
   w1,w2,M=params(Z,w0)
   assert w2==(3+(8 if w0==-5 else 9)*(Z*Z+2*Z))%13
   assert M[3]==[(f+g*(Z*Z+2*Z))%13 for f,g in zip(a,b)]
  w=w0+w0*t**4
  vals=[]
  for k in (0,8,10,12,14):
   first,ft=setup(0,{k:1}if k else {})
   u=int(evalq(first,w)[10])//13%13
   vals.append(u if not k else (u-vals[0])%13)
  assert vals=={-5:[9,7,8,8,7],-6:[11,10,4,4,10]}[w0]
  print("Next four weights; w0",w0,"even",vals,"odd",a,b)
if __name__=='__main__':audit()
def later():
 _,ft=setup(0)
 for w in (-5,-6):
  for b,c,be in [(5,0,7 if w==-5 else 1),(6,10,12 if w==-5 else 5)]:
   Y=ft({7:1,11:b,13:c})
   H=int(Y[1][13])%13
   g=H
   def test(b1,c1):
    V=ft({7:1,11:b+t**4*b1,13:c+t**4*c1})
    return (int(V[1][17])%13 if c else c1,int(V[2][11])%13)
   M=nmod_mat([list(test(0,0)),list(test(1,0)),list(test(0,1))],13)
   m1=[(int(M[1,j])-int(M[0,j]))%13 for j in (0,1)]
   m2=[(int(M[2,j])-int(M[0,j]))%13 for j in (0,1)]
   b1,c1=map(int,(-nmod_mat([list(test(0,0))],13)*nmod_mat([m1,m2],13).inv()).entries())
   V=ft({7:1,11:b+t**4*b1,13:c+t**4*c1})
   assert test(b1,c1)==(0,0)
   def error(gam):
    z=w+be*t**4+gam*t**8
    X=evalq(V[3:6],z)-(2*w+11)*V[2]
    R=evalq(V[6:],z)-9*t*t*evalq(V[3:6],z)
    assert int(X[11])%13==int(R[13])%13==0
    return ((int(X[15])+(2*w+11)*g)%13,int(R[17])%13)
   assert (H,b1,c1)==((6,5,0)if b==5 else (0,11,8))
   assert int(nmod_mat([list(error(0)),list(error(1))],13).det())==(8 if b==5 else 2)
   print("At Z/t small",w,b,c,be,H,b1,c1,error(0),error(1))
if __name__=='__main__':later()

