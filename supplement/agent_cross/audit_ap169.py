"""Independent checks of analytic scale transitions in AP169 sections 4.2,5."""
import os,ctypes
from math import comb
from flint import ctx,fmpq_mpoly_ctx,nmod_mpoly_ctx
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
T=fmpq_mpoly_ctx.get(('x','q','c','d','u'))
x,q,c,d,u=T.gens();I=x**0;o=x*0
N=nmod_mpoly_ctx.get(('x','q','c','d','u'),13)
X,Q,C,D,U=N.gens()
def red(g):
 return N.from_dict({e:(int(s.p)*pow(int(s.q),-1,13))%13 for e,s in g.to_dict().items()})
def ak(k):
 return sum((comb(13,j)*(-q)**j*comb(26-2*j,k-2*j)*(-x)**(k-2*j)for j in range(k//2+1)),o)
def h(k):
 return sum((25*comb(12,j)*(-q)**j*comb(25-2*j,k-7-2*j)*(-x)**(k-7-2*j)/(25-2*j)for j in range((k-7)//2+1)),o)
A=[ak(k)for k in range(18)];V=[I]
for k in range(1,7):V.append(-sum(V[j]*A[k-j]for j in range(k)))
def a(k,i):
 return sum((V[j]*A[k-i-j]for j in range(7-i)),o)
def R(k,i):return (a(k,i)+(2*x**13 if k==13+i else o))/13
def pure(k,i):return R(k,i)-h(k)*R(7,i)
def case42():
 for k,target in [(9,[8,3,9]),(11,[9,2,3]),(13,[5,2,10]),(15,None)]:
  at=lambda y:y.subs({'x':1,'q':1})
  S=pure(k,6)
  assert not red(at(S))
  row=[int(red(g)[(0,0,0,0,0)])for g in [at(S)/13,at(S.derivative(1)),at(pure(k,4))]]
  if target:assert row==target
  print('normalized row',k,row)
 assert red(pure(9,6))==3*X*(Q-X*X)
 assert (12+8*5)%13==0 and (7*6+3**5+8*3**3*5)%13==0
 assert (12+8*6+7*10)%13==0 and (3**5+8*3**3*6+5*3**2*10)%13==0
 for u11,u13 in ((5,0),(6,10)):
  j,e,r=[v%13 for v in (6+5*u11+11*u13,6+6*u11+12*u13,7+12*u11+6*u13)]
  assert j and all(not (4*w*w*j-4*w*e+r)%13 for w in (-5,-6))
  assert (3+10*u11+3*u13)%13 and (9+10*u11+u13)%13
  print('P5 initial triple',j,e,r)
def trunc(p,n):
 return N.from_dict({m:v for m,v in p.to_dict().items()if m[0]+m[4]+3*m[3]<=n})
def case5():
 def univ(j):return red(R(j,4)+c*R(j,6)+d*h(j)).subs({'q':1})
 Z={j:univ(j)for j in range(7,18,2)}
 P=Z[9]+C*Z[7]
 K=P.derivative(3);E=-P.subs({'d':0})
 assert K==9+C+X*X
 L={k:K*v.subs({'d':0})+E*v.derivative(3)for k,v in Z.items()}
 a=C**3*L[7];b=C*L[11];e=L[13]
 F=12*a+8*b+7*e;R0=a+7*b+8*e
 H=3**5*C**5*L[7]+8*3**3*C**3*L[11]+5*3**2*C**2*L[13]+9*C*L[15]+7*L[17]
 phi=lambda y: y.compose(X,Q,U-1,D,U)
 assert [trunc(phi(y),3)for y in (E,F,R0,H)]==[X*(p*X**2+r*U**2)for p,r in [(7,2),(1,4),(11,5),(12,9)]]
 assert trunc(phi(C**3+10*(C*univ(8)+univ(10))),3)==U**3-X*X*U
 for row in ([9,7,8,8,7],[11,10,4,4,10]):
  pole=row[0]*C**5+sum(w*C**(7-i//2)*univ(i)for w,i in zip(row[1:],(8,10,12,14)))
  assert not trunc(phi(pole),4)
 B1=-2*C**4*L[7]+C*C*L[11]+2*C*L[13]+3*L[15]
 B2=-C*C*L[11]-6*C*L[13]+8*L[15]
 for name,p in [('D',E),('F0',F),('H0',H),('B1',B1),('B2',B2)]:
  M=p.compose(X,Q,-1+Q*X+4*X**2+U*X**3,D,U)%(Q**2-3)
  m5=N.from_dict({(0,)+m[1:]:v for m,v in M.to_dict().items()if m[0]==5})
  assert not any(m[0]<5 for m in M.monoms())
  print(name,'slope^2=3, weight5',m5)
  if name.startswith('B'):assert (m5.compose(X,Q,C,D,-4*Q/3)%(Q**2-3)).is_constant()and m5.compose(X,Q,C,D,-4*Q/3)%(Q**2-3)
def orbit():
 bracket=lambda k:sum(comb(k,i)*(x+u)**i*(-u)**(k-i)for i in range(13,k+1))
 for k in (13,14,16):print('truncated',k,(bracket(k)-x**k)%(u**6))
 assert (bracket(13)-x**13)%(u**2)==13*u*x**12
 assert (bracket(14)-x**14)%(u**4)==-91*u**2*x**12-728*u**3*x**11
if __name__=='__main__':case42();case5();orbit()
def primary():
 # Bare high roots, descending coefficient arrays only.
 from flint import fmpq_mat
 def rows(p):
  def square(k,L):
   return sum(L[j]*L[k-j]for j in range(max(0,k+1-len(L)),min(k+1,len(L))))
  def root(v,n):
   r=[v[0]]
   for j in range(1,n+1):r.append((v[j]-square(j,r))/2)
   return r
  S=root(p,16);B=root(S,8)
  G={i:square(i,S)-p[i]for i in range(17,30)}
  L=[]
  for i in range(4):L.append(G[20+i]-sum(B[i-j]*L[j]for j in range(i)))
  R=[G[i+24]-sum(B[4+i-j]*L[j]for j in range(4)if i+4-j<=8)for i in range(6)]
  return [square(9,B)-S[9],G[17],L[1],R[1],G[19],G[18]],(square(10,B)-S[10],R[2]-R[0]*B[2],square(2,L)-L[0]**2*B[2])
 p=[I,o,x,o,I,o,c]+[o]*25
 F=rows(p)[0][5]
 assert F.derivative(0).subs({'x':0,'c':0})==-35*I/128
 assert F.derivative(2).subs({'x':0,'c':0})==5*I/16
 p[2]=8*c/7
 A=[];M=[]
 for k in (3,5,9,13):
  pp=p[:]
  if k!=13:pp[k]+=u
  else:
   for j in (0,2,4,6):pp[13+j]+=p[j]*u
  v=[f.derivative(4).subs({'u':0}) for f in rows(pp)[0][:5]]
  M.append([f.subs({'c':0}).to_dict().get((0,)*5,0)for f in v])
  if k==3:
   assert not any(f.subs({'c':0})for f in v[:4])
   assert v[4].subs({'c':0})==-35*I/128
  A.append([(f.derivative(2)if k==3 else f).subs({'c':0}).to_dict().get((0,)*5,0)for f in v[:4]])
 assert fmpq_mat(A).det()==-15*I.to_dict()[(0,)*5]/65536
 print('t^2-scaled odd determinant',fmpq_mat(A).det())
 print('F18,F19 pivots',-35*I/128)
 p=[X**0,0*X,X,0*X,X**0,0*X,-(X**3+2*X)/7]+[0*X]*25
 v,row=rows(p)
 assert not v[5] and row==(0,9*X**13,0)
 print('pure even polynomial identity',row)
if __name__=='__main__':primary()
