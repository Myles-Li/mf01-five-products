"""Finite non-coalescing triple chart: direct projection and mixed-characteristic lift."""
from audit_182 import *
from audit_169_finite_even import tangent
import audit_169_finite_even as even
from flint import fmpq_poly
def setup(*names):
 global R,O,I,X,Y
 t=even.setup(*names)
 R,O,I,X,Y=even.R,even.O,even.I,even.X,even.Y
 return t
def mg(a,b,c,d):
 return mul([-I-a+b,3+a,-3*I,I],[I+c-d,3+c,3*I,I])
def g5(P,fix=False):
 F,j,e,q,L,*_=checkbase(P)
 return [F[1],F[3],F[4],F[5],L[1]-(L[4]*P[29]/8 if fix else O)]
def basis():
 Y3=power(Y,3);H=mul(mon(13),Y3)
 def polar(s,n):return quo(power(Y,16),power([-s*I,I],n))[0]
 return [add(polar(1,9),polar(-1,9)),dif(polar(1,10),polar(-1,10)),H,mon(13)]
def variation(P):
 f,*_=tangent(power(Y,16))
 M=f(P)
 return [M[i]for i in (1,2,3,4,11)]
def columns():
 D,=setup('D')
 cols=basis()
 C=[variation(v) for v in cols]
 N=nmod_mat([[int(c(0))for c in row[:4]]for row in C],13).inv()
 def decode(X):
  T=variation(X)
  v=[sum((T[i]*int(N[i,j]) for i in range(4)),O) for j in range(4)]
  return v+[T[4]-sum((v[i]*C[i][4]for i in range(4)),O)]
 def key(V):
  f,*_=tangent(power(Y,16))
  z=f(V)
  return z[6]+2*z[5]-10*z[0]
 P=mul(X,power(add(Y,[D]),12))
 a,b,c,j,l=decode(P)
 assert a==3*D**9+9*D**7+10*D**6+5*D**5
 assert b==6*D**9+11*D**7+4*D**6 and c==4*D**9+4*D**7 and j==3*D**9+5*D**7
 assert l==4*D**7*(D+1)*(D+2)
 assert b.gcd(c)==D**6 and b.gcd(a)==D**5 and b.gcd(l)==D**6*(D+1) and (a-9*b).gcd(l)==D**5
 assert key(P)==7*D**3 and key(cols[2])==6 and not key(cols[3]) and b.gcd(key(P)-6*c)==D**3
 R0=add(Y,[-I])
 K3=mul(X,power(R0,10),add([12*I],scal(R0,8)),power(Y,3))
 u=decode(K3)
 assert u[1]==8 and u[4]==9 and b.derivative(0)(-1)==3 and l.derivative(0)(-1)==9
 for j in (1,3):
  V=mul(mon(j),power(add(Y,[D]),13))
  assert not any(decode(V)) and not key(V)
 print('independent shifted columns PASS')
def eight():
 z,a,b,c,d=setup('z','a','b','c','d')
 P=mul(mon(26),mg(z*z*a,z**3*b,z*z*c,z**3*d))
 f,j,e,q,*_=checkbase(P)
 F=f[0]
 U=j[1]+j[0]*e[1]-10*F
 T=j[2]+2*j[1]+j[0]*(2*e[1]+e[2])-10*F
 V=T-2*(a+c)*z*z*F-5*(a+c)*z*z*U
 def cf(q,n):return R.from_dict({(0,)+k[1:]:v for k,v in q.to_dict().items()if k[0]==n})
 assert not F%z**5 and not U%z**6 and not T%z**7 and not V%z**8
 assert cf(F,5)==6*(a*b-c*d) and cf(F,6)==cf(U,6)==3*(a**3+2*b*b-c**3-2*d*d)
 assert cf(T,7)==-(a+c)*(a*b-c*d)
 x=a
 assert cf(V,8).compose(z,c*x,b,c,b*x)==6*c*(x*c**3+4*b*b+c**3)*(x-1)**3
 W=cf(V,9);G=(c*W.derivative(1)-d*W.derivative(2)).compose(z,c,d,c,d)
 assert not G%(d*d-4*c**3)
 v=cf(T,8).compose(z,c*d,I,c,d)
 assert v==c*(d-1)*(c**3*(d**3-3*d*d-3*d+1)+8*d*d-2*d+8)
 A=c**3*(d*d+d+1)-2*(d+1);B=c**3*(d*d+d)+3*(d*d+d+1);C=v//(c*(d-1))
 assert A.resultant(B,3).gcd(A.resultant(C,3))==1
 print('weight-eight and nine equations PASS')
def project():
 D,z,y=setup('D','z','y')
 T=mul(X,power(add(Y,[D]),12))
 K=[O]
 for j in range(1,13):K=add(K,scal(power(Y,j),(comb(13,j)//13)*D**(13-j)))
 S=power(Y,8);B=power(Y,4)
 G=quo(mul(K,power(Y,3)),S)[1];L,_=quo(G,B)
 assert G[14]==3*D**9
 # Full division includes G14 in L4, L2
 assert L[4]==9*D**10+4*D**9 and L[2]==6*D**11+8*D**10+9*D**9
 m9,_,H,J=basis()
 assert variation(m9)==[8*I,9*I,12*I,8*I,2*I]
 for root in (3,9):
  # z = sigma/D, in x^26 N
  gap=-(D+12)*(1-root)/2
  a1=12*(1+root)*D-gap/(1-root);a0=a1+gap
  N=mg(z*a0,z*D,z*a1,z*D*root)
  P=mul(add(mon(26),scal(K,y)),N)
  F,j,e,q,L,*_=checkbase(P)
  def cf(f,i,j):return R.from_dict({(k[0],0,0):v for k,v in f.to_dict().items() if k[1:]==(i,j)})
  A=[]
  for k,f in enumerate([F[1],F[3],F[4],F[5],L[1]]):
   u=cf(f,4,0)*D**9+9*cf(f,1,1)*D**3
   if k==4:u+=81*D**13*cf(N[3],1,0)/8
   A.append(u)
  V=[variation(m9),variation(J),variation(T),A]
  g=gcd(list(even.minors(V)))
  assert g==D**18*(D+3)
  C=nmod_mat([[int(x(-3,0,0))*(1 if i<3 else pow(-3,-13,13))%13 for x in row] for i,row in enumerate(V)],13).transpose()
  assert C.rank()==3
  # signs: first is arbitrary m9, both endpoint columns are true P perturbations
  v=([8,6,12,1] if root==3 else [6,11,9,1])
  assert not (C*nmod_mat(4,1,v,13)).rank()
 print('cofactor locus D=-3 PASS')
def check_final(vals,delta_idx):
 z,=even.setup('s',Q=True)
 O=even.O;I=even.I
 a,c,l,d,T,h,g,w=[I*u+z*int(i==delta_idx)for i,u in enumerate(vals)]
 h=h*z;g=g*z**4;w=w*z**6
 X=[-h,I]
 core=add(mul(X,X),[d-1])
 N=mul([-I-a*z+z,3+a*z,-3*I,I],[I+c*z-l*z,3+c*z,3*I,I])
 N[5]+=26*h
 P=mul(power(core,13),N)
 for j in range(13):P=add(P,scal(power(X,2*j+1),g*fmpq(13*comb(12,j),2*j+1)*(d-1)**(12-j)))
 assert not P[31]
 P=[q%(z**9)for q in P]
 from audit_182_even import analytic
 F,j,e,q,L,S,B=analytic(P)
 l4,l2,l1=L[4],L[2],L[1]-2*F[1]/8
 Q=[l4*(2*l2-B[6]*l4),l4*(2*l1-B[5]*l4),2*l2*l1-B[3]*l4*l4]
 U=F[:3]+[r-k*F[1]/8 for r,k in zip(F[3:6],(9,12,8))]
 U+=[r-4*w*(v-w*t) for r,v,t in zip(Q,e,j)]
 def reduce(c):return int(c.p)*pow(int(c.q),-1,13)%13
 def jet(f,k):
  # f_j must contain 13^ceil((k-j)/3), including all j<k.
  # Fold 13=z^3 T only after computing on the rational input.
  g=0*z
  for j in range(k+2):
   n=max(0,(k-j+2)//3);c=f[j,]/(13**n)
   g+=reduce(c)*T**n*z**(j-k+3*n)
  assert not reduce(g[0,])
  return reduce(g[1,])
 return [jet(f,k)for f,k in zip(U,(2,3,3,4,4,4,6,7,7))]
def last_finite():
 for p in ([11,1,3,10,4,5,6,12],[9,8,9,10,4,7,11,12]):
  b=check_final(p,None)
  A=[[v-y for v,y in zip(check_final(p,j),b)]for j in range(8)]
  A=[[k%13 for k in q]for q in A]
  det=int(nmod_mat(A+[b],13).det())
  assert det==(10 if p[2]==3 else 9)
  print('rational final ramification determinant',det)
if __name__=='__main__':
 columns();eight();project();last_finite()

