"""Finite precision by weighted expansion at an even square."""
from flint import ctx
if not __debug__:raise RuntimeError('assertions required')
ctx.threads=1
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,fmpq
def outer(p=0,degree=5):
 names=tuple('zabcdefgijklmno')
 R=fmpq_mpoly_ctx.get(names)if not p else nmod_mpoly_ctx.get(names,p)
 # roots W13 (a constructed), W12=b W11=c ... W7=g.
 # F12=i,F10=j,F8=k,F7=l,F6=m,F5=n. last root o
 z,a,b,c,d,e,f,g,i,j,k,l,m,n,o=R.gens()
 O=0*z;I=1+O
 def tr(F,D=degree):return R.from_dict({x:v for x,v in F.to_dict().items() if x[0]<=D})
 def sq(V,r):
  return sum((V[h]*V[r-h]for h in range(max(0,r+1-len(V)),min(r+1,len(V)))),O)
 def coeff(q,h):return R.from_dict({(0,)+m[1:]:v for m,v in q.to_dict().items() if m[0]==h})
 def phase(A):
  S=[I,O,I,A*z**3,b*z**2,c*z**3,d*z**4,e*z**5,f*z**6,g*z**7,O,O,O,O]
  B=[I]
  for h in range(1,9):B.append(tr((S[h]-sq(B,h))/2))
  J=[tr(sq(B,h)-S[h])for h in range(14)]
  return B,J
 B,J=phase(O)
 den=phase(I)[1][9]-J[9]
 slope=coeff(den,3); assert slope.is_constant() and slope
 A=O
 for h in range(3,degree+1,2):
  A-=z**(h-3)*coeff(phase(A)[1][9],h)/slope.to_dict()[(0,)*len(names)]
 B,J=phase(A)
 assert not J[9]
 D=i;L2=tr(j*z**2-B[2]*D)
 E8=tr(z**4*k-B[4]*D-B[2]*L2)
 L1=tr(2*(z**5*l-B[5]*D-B[3]*L2))
 L=[D,O,L2,L1]
 G=[i,O,j*z**2,L1+B[3]*i,k*z**4,l*z**5,m*z**6,n*z**7,O,O]
 E=[tr(G[t]-sum(B[t-y]*L[y] for y in range(max(0,t-8),min(t+1,4))))for t in range(4,10)]
 assert not E[1] and E[0]==E8
 Q=[tr(sq(L,h))for h in range(6)]
 def proj(C):return [tr(C[h]-B[h]*C[0])for h in (2,3,5)]
 JJ=[J[h]for h in (10,11,13)]
 W=[tr(4*o**2*A-4*o*F+Z)for A,F,Z in zip(JJ,proj(E),proj(Q))]
 return R,W,coeff,A,B,JJ,proj(E),proj(Q)
def check_outer():
 R,W,C,A,B,J,E,Q=outer(0,7)
 z,a,b,c,d,e,f,g,i,j,k,l,m,n,o=R.gens()
 def change(y,w):return y.compose(*R.gens()[:-1],w)
 assert C(A,0)==6*c/5
 assert C(B[3],3)==3*c/5 and C(B[5],3)==c/5
 assert C(W[0],0)==-(4*i-o)*(12*i-7*o)/32
 assert C(W[1],3)==-c*(4*i-5*o)*(4*i-o)/80
 assert C(W[2],3)==-c*(4*i-3*o)*(4*i-o)/40
 L=4*i+z*z*(16*b*i-8*j)+z**4*(64*b*b*i-32*b*j-32*d*i+16*k)
 R0=4*c*i*k-3*c*j**2-10*i*n+5*j*l
 for y,q,rhs in zip(W,(0,3,3),(0,8*i*R0/5,0)):
  t=change(y,L)
  assert not C(t,q) and not C(t,q+2)
  r=i*C(t,q+4)-4*j*j*change(C(y.derivative('o'),q),4*i)
  assert r==rhs
 print("Leading and corrected equations over Q checked")
 R,W,C,A,B,J,E,Q=outer(13,7)
 z,a,b,c,d,e,f,g,i,j,k,l,m,n,o=R.gens()
 F=[C(y.compose(*R.gens()[:8],z*z*i,j,k,l,m,n,z*z*o),deg).subs({'j':1,'c':1,'l':3})for y,deg in zip(W,[4,7,7])]
 assert F[0].resultant(F[1],"o").gcd(F[0].resultant(F[2],"o"))==i
 U,V,R=[f.subs({'i':0})for f in F]
 assert U.gcd(V).gcd(R).is_constant()
 print("Small i eliminated",F)
from flint import nmod_mpoly_ctx
A=nmod_mpoly_ctx.get(('T','U','b'),13)
T,U,b=A.gens();O=0*T
from math import comb
R=[T**0,O,T]+[comb(25,j)*(-b)**j*U for j in range(20)]
R[13]-=2*b**13;R[15]-=2*T*b**13
W=[R[0]]
for j in range(1,15):W.append((R[j]-sum(W[k]*W[j-k]for k in range(1,j)))/2)
F={28-i:sum(W[k]*W[i-k]for k in range(i-14,15))-(R[i]if i<len(R)else 0)for i in range(15,24)}

def verify():
 check_outer()
 assert W[3]==U/2
 X=F[11].subs({'b':1})
 Y=(F[9]-3*U*F[12]).subs({'b':1})
 assert X.subs({'U':0})==10*T**2 and Y.subs({'U':0})==8*T**3
 L=(4*W[3]*F[12]*F[8]-3*W[3]*F[10]**2-10*F[12]*F[5]+5*F[10]*F[7])
 K=X.resultant(Y,'T')
 for G,factor in [(F[12],U+11),(L,1)]:
  Z=G.subs({'b':1})
  assert K.gcd(X.resultant(Z,'T'))==U**22*factor
  assert X.resultant(Y,'U').gcd(X.resultant(Z,'U'))==T**17
 assert X.subs({'U':2}).gcd(Y.subs({'U':2})).gcd(F[12].subs({'U':2,'b':1}))==1
 assert X.subs({'U':2,'T':0})==1
 X=F[11].subs({'b':0,'U':1});Y=(F[9]-3*U*F[12]).subs({'b':0,'U':1})
 assert X.gcd(Y)==T
 H={j:y.subs({'T':0,'b':0,'U':1})for j,y in F.items()}
 assert not H[12] and H[10]==4 and H[7]==6 and L.subs({'T':0,'b':0,'U':1})==5
 assert F[11].subs({'U':0})==10*b**13*T**2
 assert F[13].subs({'U':0})==b**13*T
 print('Elimination and residual identities verified')
if __name__=='__main__':verify()
