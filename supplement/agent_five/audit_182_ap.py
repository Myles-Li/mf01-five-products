"""Finite-jet checks at the AP and even-square directions. Run alongside audit_182.py."""
from audit_182 import *
from flint import fmpq_mat
from audit_182_even import gradient, analytic
import audit_182_even as even
def setup(*a,Q=False):
 global O,I,R
 v=even.setup(*a,Q=Q)
 O=0*v[0];I=O+1;R=v[0].context()
 return v
def ap_jet():
 c,g,h7,h8,h10,h11,h12,h13,h14,h15,h16,h17=setup('c','g','u','v','w','l','m','n','x','y','z','s',Q=True)
 weights=[2,7,3,4,6,7,8,9,10,11,12,13]
 def tr(f,n=13,exact=False):
  return R.from_dict({k:v for k,v in f.to_dict().items() if (dot0(k)==n if exact else dot0(k)<=n)})
 def dot0(k):return sum(i*j for i,j in zip(k,weights))
 def root(P):
  S=[I]
  for k in range(1,len(P)//2+1):S.append((P[k]-tr(sum((S[j]*S[k-j]for j in range(1,k)),O)))/2)
  return S
 def term(A,B,k):
  return tr(sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),O))
 def high(P):
  S=root(P)
  B=root(S)
  F=[term(S,S,i)-P[i]for i in range(30)]
  L=[]
  for k in range(4):L.append(F[20+k]-term(L,B,k))
  E=[F[24+k]-term(L,B,k+4)for k in range(6)]
  W=[term(L,L,k) for k in range(6)]
  rows=[]
  for k in (2,3,5):
   rows.append([term(B,B,8+k)-S[8+k],E[k]-tr(E[0]*B[k]),W[k]-tr(W[0]*B[k])])
  return [F[18],F[19],term(B,B,9)-S[9],F[17],L[1],E[1]],rows
 def build(Z):
  a,b,e,f,H=Z
  P=[I,O,a,b,I,e,c,h7,h8,f,h10,h11,h12,h13,h14,h15,h16,h17,O,g]+[O]*13
  for j in range(7):P[13+j]+=tr(H*P[j])
  return P
 def ct(f,i=0):return f[tuple(int(j==i)for j in range(12))]
 M=[]
 for j in range(5):
  q=[I,O,O,O,I]+[O]*28
  q[[2,3,5,9,13][j]]=c
  if j==4:q[17]=c
  M.append([ct(f)for f in high(q)[0]])
 q=[I,O,8*c/7,g,I,O,c]+[O]*26
 M.append([ct(f.derivative(1))for f in high(q)[0]])
 D=fmpq_mat(M).transpose()
 assert D[0,0]==D[1,1]==fmpq(-35,128)
 D=fmpq_mat([[D[i,j]for j in range(2,6)]for i in range(2,6)])
 assert int(D.det().p)%13 and int(D.det().q)%13
 m=D.inv();inv=fmpq_mat([[p[i]for i in range(2)]for p in M[:2]]).transpose().inv()
 assert [m[2,k]for k in range(4)]==[fmpq(-3,8),-1,2,8]
 Z=[O]*5
 for n in range(1,14):
  F,Q=high(build(Z))
  w=[tr(f,n,True)for f in F]
  u=[sum((m[i,k]*w[k+2]for k in range(4)),O)for i in range(4)]
  for j in range(3):Z[j+2]-=u[j]
  for i in range(2):
   Z[i]-=sum((inv[i,k]*(w[k]-sum((M[j+2][k]*u[j]for j in range(3)),O))for k in range(2)),O)
 F,Q=high(build(Z))
 V=[sum((m[i,k]*F[k+2]for k in range(4)),O)for i in range(4)]
 assert not any(F[:2]+V[:3]);T4=V[3]
 assert [tr(p,n)for p,n in zip(Z,[5,6,8,8,12])]==[8*c/7,8*h7/7,8*c*h7/7,6*c*h7/7,O]
 assert not tr(T4,8) and all(not tr(f,n)for row,n in zip(Q,[5,6,8])for f in row)
 assert ct(T4.derivative(1))==fmpq(-128,35)
 def keys(f):return tuple(f.to_dict().items())
 H=[keys(tr(f,6,True))for f in Q[0]]
 U=keys(tr(T4,9,True))
 R5=[keys(tr(f,7,True))for f in Q[1]]
 R3=[keys(tr(f,9,True))for f in Q[2]]
 R13=keys(Z[4])
 var=setup('c','g','u','v','w','l','m','n','x','y','z','s')
 c,g,h7,h8,h10,h11,h12,h13,h14,h15,h16,h17=var
 def red(vals):
  out=O
  for k,d in vals:
   v=sum(k[1:])
   if not v:d/=13
   if v>1:continue
   out+=R.from_dict({k:int(d.p)*pow(int(d.q),-1,13)%13})
  return out
 A,D,E=c**3*h7,c*h11,h13
 T=red(U)
 assert T==(-128)*pow(35,-1,13)*(c*g-12*A-8*D-7*E)
 def rem(q):return q%T
 assert [rem(c*red(f))for f in R5]==[rem(p) for p in (6*A+5*D+11*E,6*A+6*D+12*E,7*A+12*D+6*E)]
 assert [rem(red(f))for f in R3]==[rem(p) for p in (5*A+D+6*E,8*A+5*D,7*A+2*D+9*E)]
 assert [red(f)for f in H]==[p*(c**3+10*(c*h8+h10))for p in (5,10,2)]
 s=red(R13).subs({'c':1})
 t=T.subs({'c':1})
 assert not (7*s+3**5*h7+8*3**3*h11+5*3**2*h13+3*3*h15+7*h17)%t
 print('AP 13 weights and all nonlinear cross terms PASS')
def ap_tail():
 h,=setup('h',Q=True)
 D=power([h*h-1,-2*h,I],13)
 psi=[O]
 for k in range(13):psi=add(psi,scal(power([-h,I],2*k+1),fmpq(13*comb(12,k)*(-1)**(12-k),2*k+1)))
 T={}
 for i in [4,6]:
  M,rem=quo(mon(32-i),D)
  P=dif(mul(D,M),scal(psi,2*sum((m*(h+1)**k for k,m in enumerate(M)),O)))
  for j in range(7,14):
   p=P[32-j]
   T[j,i]=p/13
 x,c,w=setup('x','c','w')
 def cv(p):return R.from_dict({(k[0],0,0):int(q.p)*pow(int(q.q),-1,13)%13 for k,q in p.to_dict().items()})
 V={j:cv(T[j,4])+c*cv(T[j,6]) for j in range(7,14)}
 F=V[9]+c*V[7];a,b,d=c**3*V[7],c*V[11],V[13]
 assert F.subs({'x':0})==2*(c+1)*(c-4)
 E=c**3+10*(c*V[8]+V[10])
 J=12*a+8*b+7*d
 assert J(0,4,0)==6 and E(0,4,0)==8
 C=-1-2*x-x*x+5*x**3
 assert not F.compose(x,C,w)%x**4
 R5=[6*a+5*b+11*d,6*a+6*b+12*d,7*a+12*b+6*d]
 R3=[5*a+b+6*d,8*a+5*b,7*a+2*b+9*d]
 def q(C):return 4*C[0]*w*w-4*C[1]*w+C[2]
 assert q(R5).subs({'x':0,'c':4}).gcd(q([5,10,2]))==1
 A,B=[[y.compose(x,C,w)%x**4 for y in row]for row in (R5,R3)]
 assert all(not v%x**3 for v in A+B)
 assert (q(A)//x**3).resultant(q(B)//x**3,2)
 assert (3**5+5*8*3**3)%13
 a,h=setup('r','h')
 D,(j,e,q),F=gradient(a,I,-(a**3+2*a)/7)
 assert not j and not q and e==9*a**13
 assert [int(D[3][i](0,0)) for i in range(5,8)]==[8,4,2]
 print('AP exceptional point coefficient replay PASS')
def even_square():
 h,t=setup('r','h')
 S=add(power([t,O,I],7),mon(1,-h**13))
 L=mul(S,S)
 assert L[11]==10*h**13*t*t and L[9]==-70*h**13*t**3
 assert L[13]+2*h**13*t==h**13*t
 U=power([I,O,I],7)
 def v(P):return [quo(P,U)[1][k]for k in (13,11,9)]
 for V in [[mon(25),mon(15),mon(13)],[mon(25),mon(23),add(mon(15),mon(13,2*I))],[mon(25),mon(23),mon(21)]]:
  assert det([v(p)for p in V])
 U=power([-I,O,I],7)
 assert det([v(p)for p in [mon(13),quo(U,[I,I])[0],mul(dif(mon(13),[I]),[-I,O,I])]])
 Y=[-I,I]
 V=[O,O,I]
 for j in range(13):V=add(V,scal(power(Y,j),(-1)**j*(j+1)))
 for W in (V,power(Y,11)):
  assert det([[p[k] for k in (11,9)]for p in [power(Y,12),W]])
 y=fmpq_poly([0,1]);Q=(y+2)**13*y**15
 A=y**14
 for i in range(13,-1,-1):A+=y**i*(Q-A*A)[i+14]/2
 assert [int(((A*A-Q)[k]/13).p)*pow(int(((A*A-Q)[k]/13).q),-1,13)%13 for k in (12,11,9)]==[7,9,11]
 print('infinity even-square four points PASS')

if __name__=="__main__":
 ap_jet();ap_tail();even_square()

