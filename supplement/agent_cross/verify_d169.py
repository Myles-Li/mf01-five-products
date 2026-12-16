"""Exact low-dimensional checks of the finite 169 double-endpoint argument."""
from odd169 import *
from agent_gate.double169 import even_pair
from agent_gate.square169 import verify as verify_square
from finite169_first import analyze
from finite169_second import coef,response
def run():
 (t,w,v),((j,e,q,r,l,c),R)=get('D')
 assert j==3*(t+1)**5 and e==(t+1)**13 and not any([q,r,l])
 A,B,C=even_pair(t,0*t-1)
 V=0*t+1

 N=[t,1-2*t,t-2,V]
 S0=[-V,V]
 def convu(A,B):
  R=[0*t]*(len(A)+len(B)-1)
  for i,x in enumerate(A):
   for k,y in enumerate(B):R[i+k]+=x*y
  return R
 for i in range(7):S0=convu(S0,[t,V])
 corr=[0*t]+[(comb(13,i)//13)*((-1)**(13-i)-t**(13-i))for i in range(1,13)]
 F=convu(corr,N)
 while len(F)>=9:
  k=len(F)-9
  for h in range(8):F[k+h]-=F[-1]*S0[h]
  F.pop()
 assert F[7]==2*(t+1)**9
 assert c==C and A==10*(t+1)**16 and B==11*(t-2)*(t+1)**16 and not (2*B-c*A)
 O=R[:5]+[[e*x-j*y for x,y in zip(R[i],R[i+2])]for i in(6,7)]
 S=R[:6]
 P=S+[[x-c*y/2 for x,y in zip(R[13],R[12])]]
 U=t+1
 choices=[[0,1,5],[0,1,5,2],[0,1,5,2,6],[0,1,5,2,3],[0,1,5,2,3,6],[0,1,5,2,3,4]]
 for M,expected in [(O,[U**j for j in (9,15,15,21,26,33)]),
   (S,[U**9,U**15,t**2*U**15,U**21]),
   (P,[U**3,U**8,t*U**8,U**13,t*(t+5)*U**13,(t+2)*U**18])]:
  for cols,f in zip(choices,expected):
   assert gcd_all([v+0*t for v in minors(select(M,cols))])==f
 print('rank checks passed for',len(choices),'column sets')
 z=0*t
 Z=[[int(row[i](0,0,0,0))for i in [2,3]]+[i0]for row,i0 in zip(R[3:6],[10,7,5])]
 assert Z==[[12,6,10],[3,12,7],[5,8,5]] and det(Z)%13==3
 print('t=0 minor',Z,'determinant 3')
 print('odd shift coefficients',[(m,[coef(m,i)%13 for i in range(13-m,14-(m+1)//2)])for m in (2,3,5,7)])
 verify_square()
 analyze()
 t=-2;U=t+1;zz=(-2*U*U*pow(3,-1,13))%13
 K,al=response(t,0,13*zz)
 C=K//13%13
 assert (C,zz)==(2,8)
 base=al([1,0,0])
 assert base[0]%13==base[1]%13==0 and base[2][4]%13==6
 print('t=-2 leading high ratios',[x%13 for x in base[2]])
 matches=[]
 for x in range(13):
  u=2*U*x
  a=zz*(coef(3,10)*u+coef(3,11)*C)+zz*zz*(coef(5,8)+coef(5,9)*U)
  b=9*zz*zz*U
  if (a-base[2][4]*b)%13==0:matches.append(x)
 assert matches==[12]
 x=matches[0];u=2*U*x
 d9=zz*zz*(coef(5,8)*u+coef(5,9)*C)+zz**3*(coef(7,6)+coef(7,7)*U)
 d8=zz*zz*coef(5,8)*C+zz**3*coef(7,6)*U
 d9=d9*pow(b,-1,13)%13;d8=d8*pow(b,-1,13)%13
 assert (d9,d8)==(8,7)
 # Derivatives of the terminal rows before the secondary correction.
 y=al([1,0,0])[:2]
 y1=response(t+13,0,13*zz)[1]([1,0,0])[:2]
 assert ((y1[0]-y[0])//13%13,(y1[1]-y[1])//13%13)==(1,10)
 assert response(t,13*x,13*zz)[1]([1,13*d9,13*d8])[:2]==(65,39)
 assert response(t+13,13*x,13*zz)[1]([1,13*d9,13*d8])[:2]==(78,0)
 print('s1=12, d9=8, d8=7, equations (5,3)+(1,-3)t1=0')
if __name__=='__main__':run()


