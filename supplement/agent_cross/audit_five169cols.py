"""Independent ordinary/collision reductions and signs. Only local import is the sibling audit."""
from audit_five169 import *
from itertools import permutations
def det(M):
 # Fraction-free Bareiss and independent multiply-back on each exact division.
 M=[r[:] for r in M]
 n=len(M)
 sign=1;last=I
 for k in range(n-1):
  t=next((i for i in range(k,n) if M[i][k]),None)
  if t==None:return o
  if t!=k:M[t],M[k]=M[k],M[t];sign=-sign
  p=M[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    num=M[i][j]*p-M[k][j]*M[i][k]
    q,r=divmod(num,last)
    assert not r and q*last==num
    M[i][j]=q
  last=p
 return sign*M[-1][-1]

def op(S,M):
 b,f=square_root(S,8)
 a=coeff(M,5);c=coeff(b,7)/2
 assert coeff(b,7)==a/4
 J=b*b-S
 W=lambda P:[coeff(P,6),coeff(P,5),coeff(P,3)-c*coeff(P,4)]
 U=w=W(J);V=W(M)
 Par=[U[j]-V[j]*U[0]for j in (1,2)]
 def project(P):
  _,G=quotient(P,S)
  high=[coeff(G,i)for i in (15,14,13)]
  G-=sum(y**i*h for i,h in zip((15,14,13),high))
  L,R=quotient(G,b)
  L-=coeff(L,0)
  h21=coeff(L,3)-c*coeff(L,4)
  h25=coeff(R,7)
  # R degree strictly below 8, so h25 is independent of L's constant.
  r=2*coeff(L,1)+(2*c-2*a)*coeff(L,2)+(a*(coeff(b,6)-c*c)-coeff(b,5))*coeff(L,4)
  return high+[h21,h25,r]
 return coeff(J,7),Par,project
def testQ():
 d=A;t=B
 D=y**2+y+d+t
 M=(y*y+t)*D**2
 S=(y*y+t)**7*D
 F,J,P=op(S,M)
 assert F==11*d**4+6*d**3+4*d**2*t+10*d**2+12*d*t+10*t**2+6*t
 assert F.resultant(J[0],2).gcd(F.resultant(J[1],2))==(d+3)**4
 assert F.subs({'A':-3})==10*t*(t-2)
 assert any(h.subs({'A':-3,'B':2}) for h in J)
 Dcols=[y**26,y**27,y**13,y**13*M,y**2*M]
 V=[P(k)for k in Dcols]
 assert V[-1]==[0,0,0,0,8,0]
 h=o
 for rows in combinations(range(6),5):
  p=det([[r[i] for i in rows]for r in V])
  if not p:continue
  if rows==(0,1,2,3,4):
   assert F.subs({'A':0})==10*t*(t-2)
   assert p.subs({'A':0,'B':2})
  while True:
   g0=p.gcd(t*(d*d+t))
   if g0.is_constant():break
   p,r=divmod(p,g0);assert not r
  h=h.gcd(p.resultant(F,2))
 assert h==d
 print('ordinary quadratic: true raw minors after saturation ->',h)
 collision=F.compose(y,A,-A*A,g,Z)
 assert collision==4*A*A*(A*A+5*A+1)
 b=A;p=b*b+2*b+7
 s=2*b+11;v=-1-s;t0=3*b+11;d0=b-t0
 C=lambda g:g.compose(y,d0,t0,I,I)%p
 assert not C(F) and not C(d*d+t)
 assert not (s+d0)%p and not (s*s+t0)%p
 assert s.gcd(p)==(s*s-v*v).gcd(p)==1
 raw=[[C(h)for h in V[j]]for j in (0,2,3,4)]
 U=lambda i:(y-(2*(d+t)+11))**(16-i)*(y+2*(d+t)+11)**14*(y+1+2*(d+t)+11)**2
 M0=raw+[[C(h)for h in P(U(i))]for i in (9,10)]
 r=det(M0)%p
 assert r==11*b+9 and r.gcd(p)==1
 print('collision over quadratic extension, determinant',r)
 # Avoid assuming either ninth or tenth coefficient survives.
 S0=I+A*y+B*y*y
 h=[I]
 for j in range(1,11):
  h.append((coeff(S0,j)-sum(h[k]*h[j-k]for k in range(1,j)))/2)
 for j in range(2,11):assert not h[j]%(A*A-4*B)
 assert h[9]==8*A*(A*A+2*B)*(A*A-4*B)*B**2
 assert h[10]==9*(A*A+7*B)*(A*A-4*B)*B**3

def testS():
 D=y**3+A*y**2+B*y+g;M=D**2
 F,_,_=op(y**13*D,M)
 prod=(A**3+2*A*B+7*g)*(A**3*g+3*A*A*B*B+2*A*B*g+B**3+10*g*g)
 q,r=divmod(F,prod)
 assert not r and q and q.is_constant()
 print('cubic square: factor normalization',q)
 for j,d in enumerate((y**3+y**2+A*y-(1+2*A)/7,(y+1)**2*(y+A))):
  C=coeff(d,0);M=d*d
  F,J,P=op(y**13*d,M)
  assert not F and J[0].gcd(J[1])==[I,A**13][j]
  # D^13 = C^13 mod y^13, hence D^24 = C^26/D^2.
  V=(d**24)%(y**13)
  assert not (V*M-C**26)%(y**13)
  R=P(V)
  assert R[3]==[9*(A+4)**11*(A+7)**13,6*(A-1)**9*A**13][j]
  assert R[4].subs({'A':[-4,1][j]})
  if j:
   a=coeff(M,5)
   assert P(y**2*M)[4]==3*a/4
   r4=P(y**4*M);r6=P(y**6*M)
   assert r4[5]==-a/4
   assert r4[4].subs({'A':-2})==10 and r6[3].subs({'A':-2})==0 and r6[5].subs({'A':-2})==8
   print('A=0 obstruction',-I/4+8*I/3)
 # C=0
 for b in (6,10,0):
  d=y**3+y*y+b*y
  F,J,P=op(y**13*d,d*d)
  assert not F and P(y*y*d*d)[4]
  if b:
   assert P(b*y**11-2*y**12)[3]==I*b+3*I/2
  else:
   assert J==[0,1]
   U=(9+12*A+12*A**2+2*A**3)*y**12+(3+A)*y**11+(11+8*A)*y**10+y**9
   l=P(U)
   assert P(y**12)[3]
   assert l[3]==5*A**3+4*A**2+5*A+6 and l[5]==5*A**3+4*A**2+3*A+2
   assert l[3].gcd(l[5])==1
 print('both zero-constant subcases OK')
if __name__=='__main__':
 testQ()
 testS()
