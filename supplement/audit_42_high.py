"""Reconstruct the 42 inputs to each polynomial matrix from P.
Requires python-flint only; no C++ and no generator imports. Run from MF-01.
"""
from pathlib import Path
from math import comb
from flint import nmod_mpoly_ctx,ctx
import sys,os
if not __debug__:raise RuntimeError("assertions required")
ctx.threads=1
R=nmod_mpoly_ctx.get(('t','z','T','d','l','g'),13)
t,z,T,d,l,g=R.gens()
O=t*0;I=t**0
V=nmod_mpoly_ctx.get(('g','z','T','d','l'),13)
G,Z,Y,D,L=V.gens()
def zero_t(f):return f.compose(0*G,Z,Y,D,L,G)
def mul(A,B,n):
 result=[O]*(n+1)
 for i,u in enumerate(A[:n+1]):
  for j,v in enumerate(B[:n+1-i]):
   if u and v:result[i+j]+=u*v
 return result
def sqrt(X,n):
 out=[I]
 for i in range(1,n+1):
  out.append((X[i]-sum((out[j]*out[i-j]for j in range(1,i)),O))/2)
 return out
def init(k):
 a,b=(1+z,T)if k==3 else (1+2*z,T+3*z**2)
 # For any of the three charts, F9 is affine in g with coefficient
 # 10 W1^3 + 3 W1 W2 + 2 W3 = 2t.
 Y0=[comb(14+k,j)*(-z)**j for j in range(15+k)]
 _,w1,w2,w3=mul(Y0,[I,a,b],3)
 c=t-(10*w1**3+3*w1*w2+2*w3)/2
 e=l
 if k==2:
  H=sqrt(mul(Y0,[I,a,b,c,d],5),5)
  e-=2*H[5]+z*H[4]+2*z*z*a**3+5*z*z*a*b+3*z*z*c+9*z**3*a*a+3*z**3*b+10*z**4*a+3*z**5
 P=mul(Y0,[I,a,b,c,d,e],32)
 P[6]+=g;P[19]-=2*g*z**13
 S=sqrt(P,16);B=sqrt(S,8)
 high=[v-w for v,w in zip(mul(S,S,25),P)]
 assert not any(high[:17])
 J=mul(B,B,9)[9]-S[9]
 r=J.subs({'g':0})/2
 assert J==2*(t*g+r)
 U=[]
 for i in range(6):
  U.append(high[20+i]-sum((B[i-j]*U[j]for j in range(i)),O))
 return r,high[18],(high[17],high[19],U[1]-B[1]*U[0]/2,U[5]),[g,g*z,g*c,g*d,g*e,g*g]
def sub(F,r,n):
 co=[{}for _ in range(n+1)]
 for key,a in F.to_dict().items():co[key[-1]][key[:-1]+(0,)]=int(a)
 return sum((R.from_dict(v)*t**(n-i)*(-r)**i for i,v in enumerate(co)if v),O)
W=(0,3,6,9,12,15,18,6,12)
def check(k):
 base=Path(["agent_gate","agent_cross/q4","agent_cross/q4_170"][k-1])
 r,F18,F,U=init(k)
 rho=r.subs({'t':0})
 u=g+(r-rho)//t
 assert (u-g)*t==r-rho
 b=[t**i for i in range(7)]+[u,u**2]
 S=sub(F18,r,3);Q=zero_t(F18);H=zero_t(rho)
 assert S.degrees()[0]==9 and S.coeffs()[0]==4 and Q.degrees()[0]==3 and Q.coeffs()[0]==8 and H
 def row(f,w,orig):
  h,n=map(int,f.readline().split())
  assert h==w and n>0
  tab=[{}for _ in range(9)]
  for _ in range(n):
   j,x,y,m,v,p=map(int,f.readline().split())
   assert 0<=j<9 and min(x,y,m,v)>=0 and 0<p<13
   assert x+4*y+5*m+2*v+W[j]<=w
   a=(0,x,v,y,m,0)
   assert a not in tab[j]
   tab[j][a]=p
  err=orig-sum((R.from_dict(q)*b[i]for i,q in enumerate(tab)),O)
  assert not sub(err,r,6)%S
  assert not (zero_t(err)%Q)%H
 with (base/"six.txt").open()as f:
  for w,a in zip((6,7,9,10,11,12),U,strict=True):row(f,w,a)
  assert not f.read().strip()
 print(k,"six targets checked",flush=True)
 with (base/"relative.txt").open()as f:
  assert list(map(int,f.readline().split()))==[9,36,*W]
  for w,A in zip((17,19,21,25),F,strict=True):
   for i,u in enumerate(b):row(f,w+W[i],u*A)
   print(k,w,"all nine relations checked",flush=True)
  assert not f.read().strip()
if __name__=='__main__':
 if os.name=='nt':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 for k in map(int,sys.argv[1:]or(1,2,3)):check(k)

