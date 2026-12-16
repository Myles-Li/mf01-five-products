"""Check slice certificates by polynomial arithmetic, without search modules.
Run python -B verify.py with python-flint installed. No local imports.
"""
from flint import nmod_mpoly_ctx,ctx,nmod_mat
from math import comb
from pathlib import Path
import ctypes,os
if not __debug__:raise RuntimeError('keep assertions')
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
ctx.threads=1
U=nmod_mpoly_ctx.get(('t','z','L','b','d','g'),13)
t,z,L,b,d,g=U.gens()
Z=0*t;I=Z+1
base=Path(__file__).resolve().parent
def mul(A,B,k):
 s=[Z]*(k+1)
 for i,u in enumerate(A):
  if i>k:break
  for j,v in enumerate(B[:k-i+1]):s[i+j]+=u*v
 return s
def power(A,m,k):
 s=[I]
 for i in range(m):s=mul(s,A,k)
 return s
def forms(l):
 a=1+2*z if l is None else l*z
 c=t-(5*z*a*a+11*z*b+10*a**3+3*a*b)/2
 Y=[comb(16,i)*(-z)**i for i in range(17)]
 rev=[I,a,b,c,d,Z]
 H5=power(mul(Y,rev,5),7,5)
 e=L-(2*H5[5]+z*H5[4]+2*z**2*a**3+5*z**2*a*b+3*z**2*c+9*z**3*a**2+3*z**3*b+10*z**4*a+3*z**5)
 rev[-1]=e
 Q=sum(s*z**(5-i)for i,s in enumerate(rev))
 P=mul(Y,rev,32)
 P[6]+=g
 P[19]-=2*g*z**13
 H=power(P,7,16)
 for i in range(13,17):H[i]-=P[1]**13*H[i-13]/2
 assert 2*H[5]+z*H[4]+2*z**2*a**3+5*z**2*a*b+3*z**2*c+9*z**3*a*a+3*z**3*b+10*z**4*a+3*z**5==L
 C=power(P,10,8)
 G=[x-y for x,y in zip(mul(H,H,32),P)]
 J=[x-y for x,y in zip(mul(C,C,13),H)]
 assert not any(G[:17]+J[:9])
 A=mul(G[20:24],power(C,12,3),3)
 E=[x-y for x,y in zip(G[20:30],mul(C,A,9))]
 assert not any(E[:4])
 assert J[9].derivative(5)==2*t
 r=J[9].subs({'g':0})/2
 Fs=[G[17],G[19],A[1]-C[1]*A[0]/2,E[5]-C[1]*E[4]]
 if l==1:
  point=(int((t-c+12)(0,1,8,10,9,8)),1,8,10,9,8)
  assert [int(u(*point))for u in (c,e,Q)]==[12,7,1]
  assert not any(int(u(*point))for u in [J[9],G[18]]+Fs)
  def proj(v):
   y=[v[i]-C[i]*v[0]for i in range(6)]
   return [y[2],y[3],y[5]-C[1]*y[4]/2]
  M=[[int(x(*point))for x in col]for col in (proj(J[8:]),proj(E[4:]),proj(mul(A,A,5)))]
  assert M==[[0,4,2],[2,1,0],[6,7,4]] and nmod_mat(M,13).det()
 goals=[g,g*g,g*e,g*Q,e*g*Q]+[g*Q*x for x in (b-10*z*z,c-12*z**3,d-9*z**4,e-7*z**5,g-8*z**6)]
 return r,G[18],Fs,goals
def clear_g(p,r,m):
 parts=[{}for _ in range(m+1)]
 for e,v in p.to_dict().items():
  assert e[-1]<=m
  parts[e[-1]][e[:-1]+(0,)]=int(v)
 return sum((U.from_dict(P)*t**(m-i)*(-r)**i for i,P in enumerate(parts)if P),Z)
def check(l):
 r,F18,Fs,goals=forms(l)
 P9=clear_g(F18,r,3)
 assert P9.degrees()[0]==9 and P9.coeffs()[0]==4
 rho=r.subs({'t':0})
 tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
 T=nmod_mpoly_ctx.get(('g','z','L','b','d'),13)
 gg,zz,LL,bb,dd=T.gens()
 def at0(p):return p.compose(gg*0,zz,LL,bb,dd,gg)
 u0=gg+at0(r.derivative(0))
 R0=at0(F18)
 assert R0.degrees()[0]==3 and R0.coeffs()[0]==8 and at0(rho)
 F=[clear_g(x,r,4)for x in Fs]
 for index in ([-1,6,7,8,9]if l==1 else [-1]):
  co=[{} for _ in range(36)];target=None
  with (base/f'slice{l}_{index}.cert').open() as f:
   for line in f:
    k,n,j,A,B,D,h,v=map(int,line.split())
    if target is None:target=(k,n)
    assert (k,n)==target and 0<=j<36 and A==0 and min(B,D,h)>=0 and 0<v<13
    w=(17,19,21,25)[j//9]+(0,3,6,9,12,15,18,6,12)[j%9]
    C=n-w-2*B-4*D-5*h
    assert C>=0
    key=0,C,h,B,D,0
    assert key not in co[j]
    co[j][key]=v
  k,n=target
  if l==1:assert k==(index if index!=-1 else 5)
  else:assert k in (0,1,2,3,4)
  goal=goals[k]*z**(n-(6,12,11,11,16,13,14,15,16,17)[k])
  total=-clear_g(goal,r,6);total0=-at0(goal)
  for i,x in enumerate(Fs):
   M=sum((U.from_dict(co[9*i+j])*tb[j]for j in range(9)),Z)
   total+=M*F[i]
   M0=sum((at0(U.from_dict(co[9*i+j]))*v for j,v in [(0,1),(7,u0),(8,u0**2)]),gg*0)
   total0+=M0*at0(x)
  assert not total%P9 and not ((total0%R0)%at0(rho))
  print('verified',l,'target',k,'weight',n,'terms',sum(map(len,co)),flush=True)
if __name__=='__main__':
 for l in range(13):check(l)

