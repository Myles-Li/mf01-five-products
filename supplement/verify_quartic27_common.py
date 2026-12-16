"""Local tests at X^13 (X-1)^17 for the three contact-sum-27 cases."""
from frob_square import nmod_mpoly_ctx, determinant, quad_obst
if not __debug__: raise RuntimeError("enable assertions")
from verify_square27_unit import coeff
from flint import nmod_poly as P,nmod_mat
def num(q,m):return int(q.p)*pow(int(q.q),-1,m)%m
class Local:
 def __init__(self,a=12,m=169):
  self.a,self.m=a,m
  self.z=P([0,1],m)
  self.I=self.z**0
  self.o=0*self.z
  self.Phi=[[num(coeff(a,i)[j],m) for j in range(33)]for i in range(7)]
 def base(self):
  return [self.I*c for c in [6,1,6]+[0]*10+[1,-2]]
 def eval(self,w,z):
  I=self.I;o=0*z
  W=w+[I,z]
  C=[sum(W[k]*W[i-k]for k in range(max(0,i-16),min(i,16)+1))for i in range(33)]
  F=[C[i]-sum(C[26+j]*self.Phi[j][i]for j in range(7))for i in range(26)]
  S=[I,I]+[w[i]*z**(15-i)for i in range(14,2,-1)]
  B=[I]
  for i in range(1,9):
   B.append((S[i]-sum(B[k]*B[i-k]for k in range(1,i)))/2)
  def sq(h,i):return sum(h[k]*h[i-k]for k in range(max(0,i-len(h)+1),min(i,len(h)-1)+1))
  J=[sq(B,i)-S[i] for i in range(9,14)]
  def pi(D):
   return [D[2]-D[0]*B[2],D[3]-D[0]*B[3],D[5]-D[0]*B[5]-(D[4]-D[0]*B[4])/4]
  # coefficient vectors for the two high rows
  def high(g):
   L=[]
   for i in range(4):L.append(g[i]-sum(L[j]*B[i-j] for j in range(i)))
   E=[g[i+4]-sum(L[j]*B[i+4-j]for j in range(4) if i+4-j<=8)for i in range(6)]
   return [L[1]-L[0]/4,E[1]-E[0]*B[1]],L,pi(E),pi([sq(L,i)for i in range(6)])
  v=high([I]+[o]*9)[0];u=high([o,I]+[o]*8)[0]
  D=v[0]*u[1]-v[1]*u[0]
  g=[o,o]+[F[j]*z**(10-j)for j in range(10,2,-1)]
  h=high(g)[0]
  k=h[0]*u[1]-h[1]*u[0]
  l=v[0]*h[1]-v[1]*h[0]
  g=[-k,-l]+[D*f for f in g[2:]]
  _,L,e,q=high(g)
  return F[13:26]+[D*F[12]+z*z*k,D*F[11]+z*l],J[0],[J[1],J[2],J[4]-J[3]/4],e,q,L,F,k,l
 def jac(self,w):
  z=self.z; mat=[]
  for j in range(15):
   W=w[:];W[j]+=z
   mat.append([int(f[1])%13 for f in self.eval(W,self.o)[0]])
  return nmod_mat(mat,13).transpose()

def lift(s,z,free,n):
 # First k rows, first k unknowns. Last 15-k entries prescribed.
 k=15-len(free)
 w=s.base()[:k]+free
 A=nmod_mat([r[:k] for r in s.jac(s.base()).tolist()[:k]],13)
 assert int(A.det())=={15:5,14:12,13:7}[k]
 B=A.inv()
 for m,stop in ((1,n),(13,0)):
  if m>=s.m: break
  for j in range(stop+1):
   H=s.eval(w,z)[0][:k]
   assert all(int(f[j])%m==0 for f in H)
   r=B*nmod_mat(k,1,[int(f[j])//m%13 for f in H],13)
   w=[c-int(h)*m*s.z**j for c,h in zip(w,r.entries())]+free
 out=s.eval(w,z)
 assert all(int(f[j])%13==0 for f in out[0][:k] for j in range(n+1))
 assert all(not f[0] for f in out[0][:k])
 return out,w


def constants():
 for a in (10,11,12):
  s=Local(a)
  free=s.base()[25-a:]
  if a==11:free[0]+=s.z
  out,w=lift(s,s.o,free,3)
  assert int(out[1][0])==11*13
  H,K=out[0][13:]
  if a==11:
   F=out[-3][10]
   assert [int(h[0])for h in [K,F]]==[5*13,7*13]
   assert [int(h[3])%13 for h in [K,F]]==[3,0]
   assert all(not int(h[i])%13 for i in (1,2)for h in [K,F])
   assert [int(w[13][i])%13 for i in (1,2)]==[12,6]
  if a==12: assert [int(h[0])for h in [H,K]]==[7*13,8*13]
 print("three Jacobians and constants mod 169 OK")


def projected():
 T=nmod_mpoly_ctx.get(('q',),13)
 q,=T.gens();o=0*q;I=q**0
 F,j,E,S,M,pr,last=quad_obst(I,o,o,I,'direct')
 assert j==[o,o,I] and M==[o]*4+[I,2*I,I]
 h=pr([o]*10+[q])[0][3:]
 v=(h[1]-2*h[0])/12
 w=-h[0]-9*v
 V=M+[o]*3+[q,w,v]
 h,L,e=pr(V)
 assert not any(h)
 r,u,t=last(L);d,e1,f=e
 assert e==[9*q+1,2*q+2,7*q+3]
 assert last(L)==[9*q*q,12*q*q,7*q*q]
 det=determinant([j,e,last(L)])
 R=4*d*d*t-4*d*r*f+r*r
 assert det==12*(q+6)*q*q and R==3*(q+9)*(q+11)*q*q
 assert det.gcd(R)==q*q
 print("projected conic obstruction OK")


def critical():
 s=Local(12,13)
 t=s.z;o=s.o
 def at(a,z,n):
  b=2-a;c=1-a+t
  free=[c*(1+z*b),-b*(1+z*b)+c*z]
  out,_=lift(s,z,free,n)
  return out[0][13:]+[out[-3][9]]
 # H12/t has a-derivative 1, H11/t has a-derivative 0.
 for a in (o,t):
  H,K,F=at(a,o,2)
  assert H.truncate(3)==t*a and not K.truncate(3)
 def solve(z,n):
  a=o
  for j in range(1,n):
   h=at(a,z,j+1)[0]
   a-=int(h[j+1])*t**j
  H,K,F=at(a,z,n)
  assert H.truncate(n+1)==0
  return a,K,F
 # The difference with z=t^10 reads off the linear term in z up to t^9.
 a,K,F=solve(o,19)
 b,N,G=solve(t**10,19)
 assert a.truncate(8)==9*t**7
 assert K.truncate(10)==t**9 and F.truncate(5)==6*t**4
 assert (N-K).truncate(20)==6*t**19
 print("implicit curve over F13, first nonzero H11 and F9 OK")


if __name__=='__main__':
 constants()
 projected()
 critical()

