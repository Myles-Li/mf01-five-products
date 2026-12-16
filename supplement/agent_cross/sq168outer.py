"""Elimination at the first interior scale for x^2(x^2+1)^2, (12,14)."""
from flint import nmod_mpoly_ctx,ctx
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
from math import comb
Q=nmod_mpoly_ctx.get(('T','k','b','a'),13)
T,k,b,a=Q.gens()
def setup(U):
 # b stands for a^13
 S=b+k**13
 R=[T**0,0*T,T]+[k**i*U for i in range(13)]+[-b*k**i*U for i in range(8)]
 R[13]-=S;R[15]-=T*S
 W=[R[0]]
 for i in range(1,15):
  W.append((R[i]-sum(W[j]*W[i-j]for j in range(1,i)))/2)
 F={28-i:sum(W[j]*W[i-j]for j in range(i-14,15))-R[i]for i in range(15,24)}
 F[13]+=U*(a-k)**12+(b-k**13)*(T+a*a)
 L=4*W[3]*F[12]*F[8]-3*W[3]*F[10]**2-10*F[12]*F[5]+5*F[10]*F[7]
 return F,W,L
def initial():
 F,W,L=setup(1)
 A,B=F[11],F[9]-3*F[12]
 return A,B,F[12],L,F[13]


def check_input():
 # Expand the full factors independently from the closed coefficients in setup.
 x=a
 U=1
 H=(x**13-b)*(x-k)**13*(x*x+T)+(x**13-b)*(x-k)**12*U
 F,W,L=setup(U)
 d=H.to_dict()
 def c(j):return sum((q*T**u*k**v*b**z for (u,v,z,i),q in d.items() if i==j),T*0)
 S=[T**0]
 for i in range(1,15):S.append((c(28-i)-sum(S[j]*S[i-j]for j in range(1,i)))/2)
 assert S==W
 for i in range(15,24):
  r=sum(S[j]*S[i-j]for j in range(i-14,15))-c(28-i)
  if i==15:r+=U*(a-k)**12+(b-k**13)*(T+a*a)
  assert F[28-i]==r

def test():
 from flint import nmod_mat
 check_input()
 A,B,I,L,F=initial()
 C=F.compose(T**13,k**13,b**13,b)
 D=A.resultant(B,'b')
 D0=T**3+2*T*T*k*k+T*k**4+4*T*k-k**3-3
 phi=(a-k)*(a*a+T)+1
 assert phi.resultant(phi.derivative('a'),'a')==4*D0
 assert not D%D0
 D1=D//D0
 assert D1.degrees()==(7,12,0,0)
 assert D0.resultant(A.derivative('b'),'T').gcd(D0.resultant(B.derivative('b'),'T'))==1
 R=[D1.resultant(A.resultant(Z,'b'),'T')for Z in (I,L)]
 assert [g.degrees()[1]for g in R]==[65,179]
 h=(k**3+3)*(k**9+10*k**6+6)*(k**3-5)
 def red(q):return (q%D1)%h
 def image(q):
  v=red(q).to_dict()
  return [int(v.get((i,j,0,0),0)) for i in range(7) for j in range(15)]
 def cols(p):return [image(T**i*k**j*p)for i in range(7)for j in range(15)]
 raw=[]
 for P in (A,B):
  g=P.derivative('b');p=-P.subs({'b':0})
  assert P==g*b-p
  d=C.degrees()[2]
  J=sum((v*T**i*k**j*p**l*g**(d-l) for (i,j,l,_),v in C.to_dict().items()),k*0)
  K=J%D1
  assert K.degrees()[0]<7
  H=D1.resultant(K,'T')
  R=[m.gcd(H)for m in R]
  raw+=cols(red(K))
  print('additional eliminant degree',H.degrees()[1], 'gcd degrees',[m.degrees()[1] for m in R])
 assert not any(h**13%m for m in R)
 for Z in (I,L):
  acts=raw+cols(red(A.resultant(Z,'b')))+cols(red(B.resultant(Z,'b')))
  assert nmod_mat(acts,13).rank()==nmod_mat(acts+[image(D0)],13).rank()==87
 print('D0 lies in both spans of rank 87')
 P=(a-k-1)**7*(a-k)**6
 def c(j):return sum(v*k**i for (_,i,_,l),v in P.to_dict().items()if l==j)
 assert c(11).gcd(c(9)+3*(k-6)**2*c(12))==k-3
 i,j,z,l,n=[c(q).subs({'k':3})for q in (12,10,8,7,5)]
 assert i==6 and 8*i*z-6*j**2-10*i*n+5*j*l==1
 print('noncollision square, unique exceptional k=3 excluded')
 F,W,L=setup(0)
 assert F[11]==5*T*T*(k**13+b)
 assert F[13]==6*T*k**13+8*T*b-k**13*a**2+b*a*a
 print('case U zero OK')
if __name__=='__main__':test()
