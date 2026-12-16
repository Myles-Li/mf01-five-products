"""Check the (10,17) B5=0 chart via direct univariate remainders.
Run inside or outside the project with B5unit.cert.
Only Python and python-flint; no search code, row reductions or multiplication tables.
"""
from flint import nmod_mpoly_ctx,ctx
from math import comb
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
U=nmod_mpoly_ctx.get(('t','z','a','b','d','g'),13)
t,z,a,b,d,g=U.gens()
Z=0*t;I=Z+1
weights=(0,3,6,9,12,15,18,6,12)
blocks=(17,19,21,25,29)
root=Path(__file__).parent
def mul(A,B,k):
 out=[Z]*(k+1)
 for i,u in enumerate(A):
  if i>k:break
  if u:
   for j,v in enumerate(B[:k-i+1]):
    if v:out[i+j]+=u*v
 return out
def power(A,n,k):
 out=[I]
 for i in range(n):out=mul(out,A,k)
 return out
def forms(level):
 # Slots now t,z,a,b,d,g. 8*B5 has coefficient 8 on e.
 c=t+9*z**3+7*z*z*a+z*a*a+10*z*b+8*a**3+5*a*b
 rev=[I,a,b,c,d,Z]
 Y=[comb(17,i)*(-z)**i for i in range(18)]
 def six(P):
  C=power(P,10,6)
  U=power(C,3,6)
  K=mul([Z]+[x/(i+1)for i,x in enumerate(U)],power(P,5,6),6)
  theta=10*P[1]**3+3*P[1]*P[2]+2*P[3]
  return 6*K[6]+P[1]*K[5]-(10*P[1]**2+P[2])*theta
 assert not level
 e=-six(mul(Y,rev,6))/8
 rev[-1]=e
 P=mul(Y,rev,32)
 P[6]+=g
 P[19]-=2*g*z**13
 H=power(P,7,16)
 for i in range(13,17):H[i]-=P[1]**13*H[i-13]/2
 assert not six(P)
 C=power(P,10,8)
 G=[x-y for x,y in zip(mul(H,H,32),P)]
 J=[x-y for x,y in zip(mul(C,C,11),H)]
 assert not any(G[:17]+J[:9])
 L=mul(G[20:24],power(C,12,3),3)
 E=[x-y for x,y in zip(G[20:28],mul(C,L,7))]
 assert not any(E[:4])

 assert J[9].derivative(5)==2*t
 r=J[9].subs({'g':0})/2
 assert J[9]==2*(t*g+r) and r//t**3==10
 W=P[:10];V=power(W,5,20)
 C3=power(C,3,6)
 K=mul([Z]+[x/(i+1)for i,x in enumerate(C3)],V,7)
 nums=[]
 for i in range(8):
  if i<3:
   nums.append(Z);continue
  f=sum((3*j-2*i-38)*W[j]*H[19+i-j]for j in range(i+3,10))+2*(i-3)*g*z**13*H[i]
  assert not f%(z*z)
  nums.append(f//(z*z))
 A23=-mul(nums,K,7)[7]
 A24=-mul(nums,V,7)[7]
 D7=6*V[6]+W[1]*V[5]
 D6=6*K[6]+W[1]*K[5]
 P29=D7*A23-D6*A24
 return r,G[18],[G[17],G[19],L[1]-C[1]*L[0]/2,E[5]-C[1]*E[4],P29]

def clear_g(p,r,m):
 # t^m p(g=-r/t), with ordinary polynomial arithmetic.
 parts=[{}for _ in range(m+1)]
 for ex,v in p.to_dict().items():
  assert ex[-1]<=m
  parts[ex[-1]][ex[:-1]+(0,)]=int(v)
 return sum((U.from_dict(k)*t**(m-i)*(-r)**i for i,k in enumerate(parts)if k),Z)

def verify(level,degree,goal_power):
 r,F18,Fs=forms(level)
 N=clear_g(F18,r,3)
 assert N.degrees()[0]==9 and N//t**9==4
 rho=r.subs({'t':0})
 tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
 co=[{}for _ in range(9*len(blocks))]
 mult=[0]*len(blocks)
 with (root/'B5unit.cert').open()as f:
  for line in f:
   k,n,j,A,B,D,H,v=map(int,line.split())
   assert k==0 and n==degree and 0<=j<len(co) and min(A,B,D,H)>=0 and 0<v<13
   assert level or H==0
   C=n-blocks[j//9]-weights[j%9]-A-2*B-4*D-5*H
   assert C>=0
   key=0,C,A,B,D,0
   co[j][key]=(co[j].get(key,0)+v)%13
   mult[j//9]+=1
 print('block counts',mult,flush=True)
 # t=0: u=g+r'(0), rho=0. Put g first in the new ring.
 V=nmod_mpoly_ctx.get(('g','z','a','b','d'),13)
 gg,zz,aa,bb,dd=V.gens()
 def at0(p):return p.compose(0*gg,zz,aa,bb,dd,gg)
 u0=gg+at0(r.derivative(0))
 total=Z
 total0=0*gg
 for i,x in enumerate(Fs):
  f=sum((U.from_dict(co[9*i+j])*tb[j]for j in range(9)),Z)
  total+=f*clear_g(x,r,6)
  f0=sum((at0(U.from_dict(co[9*i+j]))*v for j,v in [(0,1),(7,u0),(8,u0**2)]),0*gg)
  total0+=f0*at0(x)
  print('block',i+1,'g-degree',x.degrees()[-1],'terms',len(total),flush=True)
 goal=z**goal_power*t**8 if level else -z**goal_power*r*t**7
 assert not (total-goal)%N
 goal0=zz**goal_power if level else zz**goal_power*gg
 F0=at0(F18)
 assert F0//gg**3==8
 assert not ((total0-goal0)%F0)%at0(rho)
 print('Both t charts verified for B5=',level,flush=True)
if __name__=='__main__':
 if '--forms' in sys.argv:
  for l in (0,):print('level',l,[(len(x),x.degrees()[-1])for x in forms(l)[2]])
 else:
  verify(0,71,65)

