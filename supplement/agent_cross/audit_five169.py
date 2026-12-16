"""Independent audit of agent_five/ORIGIN169.md. No imports from other project files."""
from itertools import combinations
import os,ctypes
from flint import ctx,nmod_mpoly_ctx
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
T=nmod_mpoly_ctx.get(('y','A','B','g','Z'),13)
y,A,B,g,Z=T.gens()
o=y*0;I=o+1
Y=y**13-1
def coeff(F,j):
 return T.from_dict({(0,)+m[1:]:n for m,n in F.to_dict().items()if m[0]==j})
def quotient(P,S):
 Q,R=divmod(P,S)
 assert P==Q*S+R
 assert R.degrees()[0]<S.degrees()[0]
 return Q,R

def square_root(P,j,cut=lambda f:f):
 """Polynomial Newton cancellation at infinity, including the first Laurent coefficient."""
 S=y**j
 for k in range(j-1,-2,-1):
  a=coeff(cut(P-S*S),k+j)/2
  if k<0:return S,a
  S+=y**k*a

def weight_jet(ws,N):
 def wt(m):return sum(a*b for a,b in zip(ws,m[1:]))
 def at(P,n):return T.from_dict({m:c for m,c in P.to_dict().items()if wt(m)==n})
 def cut(P,n=N):return T.from_dict({m:c for m,c in P.to_dict().items()if wt(m)<=n})
 def lo(P):return min((wt(m)for m in P.to_dict()),default=999)
 D=y**3+A*y+B
 W=o
 # Solve directly by matching 13..25 after division by Y^2, order by order.
 for j in range(0,N+1):
  F=2*Y*D*W+g*W**2-Y
  m,r=quotient(at(F,j),Y**2)
  u,r0=quotient(r,Y)
  if u:W-=((y**10*u)%Y)/2
 m,r=quotient(cut(2*Y*D*W+g*W**2-Y),Y**2)
 u,V=quotient(W**2,Y)
 assert not cut(r-g*V)
 assert not cut(m-2*(D*W//Y))
 M=cut(D**2+g*m)
 assert coeff(M,3)==2*B
 assert not coeff(M,5)
 S=cut(Y*D+g*W)
 Bstar,f=square_root(S,8,cut)
 assert not coeff(Bstar,7)
 assert coeff(Bstar,5)==B/2
 # Include all terms through z^2 and divide G by Gamma^2 first.
 V=cut(V-8*((y-1)**2+Z*(y-1)**4/2+Z**2*(y-1)**6/3)*M)
 L,Rem=quotient(V,Bstar)
 L=cut(L-coeff(L,0));Rem=cut(Rem)
 ls=[coeff(L,j)for j in range(5)]
 bs=[coeff(Bstar,j)for j in range(9)]
 Dgate=cut(2*ls[1]-bs[5]*ls[4])
 qgate=cut(2*ls[2]*ls[1]-bs[3]*ls[4]**2-2*B*(2*ls[4]*ls[2]-bs[6]*ls[4]**2))
 # For 34 and 21, use l3=0 AFTER taking the complete quotient.
 if ws==(2,3,6,11):
  assert [lo(h)for h in [f,ls[3],Dgate,qgate]]==[9,9,11,21]
  assert at(f,9)==10*B*(A**3+10*B**2+5*g)
  assert at(ls[3],9)==5*B*(A**3+5*B**2+4*g)
  assert at(Dgate,11)==9*A*B*(A**3+B**2+4*g)+6*Z
  z0=(-(at(Dgate,11)-6*Z)/6).subs({'g':8,'B':1})
  assert at(qgate,21).compose(y,A,I,8*I,z0)%(A**3-2)==10
  print('weight 9-11-21 OK')
 elif ws==(2,16,6,24):
  assert [lo(h)for h in [f,ls[3],Dgate,qgate]]==[22,22,24,34]
  X,Y1,D1=at(f,22),at(ls[3],22),at(Dgate,24)
  assert X==9*A**8*g+3*A**5*g**2+10*A**3*B+6*A**2*g**3+11*B*g
  assert Y1==10*A**11+5*A**8*g+5*A**3*B+4*A**2*g**3+7*B*g
  assert D1==3*A**12+12*A**9*g+9*A**4*B+4*A**3*g**3+10*A*B*g+2*g**4+6*Z
  z0=-(D1-6*Z)/6
  X,Y1,Q=[h.subs({'A':1})for h in (X,Y1,at(qgate,34).compose(y,A,B,g,z0))]
  assert Q==7*(B+g**3+7*g**2+8*g)*(g+9)**2
  # X,Y1 linear in B; Q linear in B. Compute the Sylvester minors explicitly.
  R=lambda x,q:x.derivative(2)*q-x*q.derivative(2)
  assert R(X,Y1).gcd(R(X,Q))==(g+9)*(g+11)
  J=X.derivative(2)*Y1.derivative(3)-Y1.derivative(2)*X.derivative(3)
  for k in (2,4):
   assert X.subs({'g':k}).degrees()[2]==1
   assert X.subs({'g':k,'B':0})==Y1.subs({'g':k,'B':0})==0
   print('weight 22-24-34: g =',k,'Jacobian',J.subs({'g':k,'B':0}))
 elif ws==(15,42,6,24):
  sub=lambda F:F.subs({'g':1,'Z':4})
  assert sub(cut(f,48))==2+6*A*A+11*B
  assert sub(cut(ls[3],48))==4*A*A+7*B+9
  assert sub(cut(ls[4],21))==7*A
  assert sub(cut(bs[3],18))==11
  assert sub(cut(Dgate,24))==0
  assert lo(ls[2])>=24
  # Replace l_1 by B_5 l_4/2 when using the Dgate condition.
  q0=(ls[2]*bs[5]*ls[4]-bs[3]*ls[4]**2-2*B*(2*ls[4]*ls[2]-bs[6]*ls[4]**2))
  assert sub(cut(q0,60))==-11*(7*A)**2
  # Substitute the recovered M in the degree-32 input BEFORE taking either root.
  P=cut((y-1)**26*M+g*(y-1)**13+8*g*g*((y-1)**2+Z*(y-1)**4/2+Z**2*(y-1)**6/3)*M)
  Sraw,sm1=square_root(P,16,cut)
  assert Sraw==S
  Graw=cut(Sraw**2-P)
  assert not cut(Graw-g*g*V)
  assert sub(cut(coeff(Graw,11),60))==4*A*A+7*B+9
  print('weight 48,60 symbolic in alpha,beta OK')
def refcurves():
 for k in (2,4):
  D=y**3+A*y;G=k*A**3
  W=7*y**10+6*A*y**8+7*A**2*y**6+(6*A**3+8*G)*y**4+(7*A**4+2*A*G)*y**2+6*A**5+9*A**2*G
  M=D**2+2*G*(D*W//Y)
  P=(y-1)**26*M+G*(y-1)**13
  S,sm1=square_root(P,16)
  assert S==Y*D+G*W
  bs,f=square_root(S,8)
  assert not f
  GR=S*S-P
  assert GR==G**2*((W*W)%Y)
  assert coeff(GR,11)==coeff(GR,9)==0
  L,R=quotient(GR-8*G**2*((y-1)**2+Z*(y-1)**4/2)*M,bs)
  assert coeff(L,3)==0
  assert 2*coeff(L,1)-coeff(bs,5)*coeff(L,4)==6*G**2*Z
  print('exact full-polynomial reference/Jacobian obstruction g =',k,'OK')
if __name__=='__main__':
 refcurves()
 weight_jet((2,3,6,11),21)
 weight_jet((2,16,6,24),34)
 weight_jet((15,42,6,24),60)

