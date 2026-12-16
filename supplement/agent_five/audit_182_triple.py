"""Rational checks for the two triple loci at contact at least 13,14."""
from flint import fmpq,fmpq_poly as Q,nmod_poly as P,nmod_mat,fmpq_mat
from math import comb
if not __debug__:raise RuntimeError('enable assertions')
X=Q([0,1]);Y=X*X-1;T=X**13*Y**3;Gamma=X**13
def rd(u):
 p=fmpq(u)
 return int(p.p)*pow(int(p.q),-1,13)%13
def md(F):return P([rd(v)for v in F],13)
def pol(i):return Y**16//(X-(1 if i>0 else -1))**abs(i)
def col(F):
 G=F%Y**8
 L,E=divmod(G,Y**4)
 return [G[15],G[14],G[13],L[3],E[7],L[4],L[2],L[1],E[6],E[5],E[3]]
def vec(F):return list(map(rd,col(F)))
def fit(Fs,ids):
 A=fmpq_mat([[col(f)[k] for f in Fs]for k in ids])
 assert rd(A.det())
 def corr(P):
  b=fmpq_mat([[col(P)[i]]for i in ids]);x=A.solve(b)
  return [x[i,0]for i in range(len(ids))]
 return corr
def cols():
 PP=[pol(9),pol(-9),pol(-10),T,Gamma]
 corr=fit(PP,range(5))
 def response(F):
  b=corr(F)
  w=vec(F-sum(h*k for h,k in zip(b,PP)))
  assert not any(w[:5])
  return rd(-b[3]),rd(-b[4]),w[7],w[9],w[10]
 assert list(map(rd,corr(pol(10))))==[5,8,12,0,0]
 assert response(-2*pol(11))==(11,4,9,8,8)
 for H,a,b,expect in [(8,1,7,(8,10,7,7,7)),(5,4,11,(7,12,11,11,11))]:
  Vp=H*(pol(10)-5*pol(9));Vm=H*(pol(-10)+5*pol(-9))
  G=-2*((Vp+Vm)%Y**8)
  L=G//Y**4
  f=(X-1)**2
  E=-2*b*pol(12)+a*((G//f)/2-((Vm//f)%Y**8)-(Y**4//f)*L/4)
  assert response(E)==expect
  R=Q([c*(-1)**i for i,c in enumerate(E)])
  assert response(R)==tuple((-e)%13 for e in expect)
 K=sum(fmpq(comb(13,k),13)*Y**(k+3) for k in range(1,13))
 assert vec(K+2*(pol(9)-pol(-9)))[:7]==[0]*5+[9,1]
 assert vec(-2*(8*(pol(9)-pol(-9))+pol(10)+pol(-10)))[:7]==[0]*5+[6,1]
 pair=[pol(9)+pol(-9),pol(10)-pol(-10),T,Gamma]
 O=fit(pair,[0,2,3,4])
 for p,z in [(25,[1,8,8,8,2]),(23,[7,1,1,3,6]),(21,[3,0,7,5,2])]:
  b=O(X**p)
  R=X**p-sum(v*w for v,w in zip(b,pair))
  assert list(map(rd,b))+[vec(R)[7]]==z
 print('rational high rows, both crossing tables, endpoint projections PASS')
def mul(A,B,n=12):
 out=[0*X for _ in range(n+1)]
 for i,a in enumerate(A):
  for j,b in enumerate(B[:n+1-i]):out[i+j]+=a*b
 return out
def expn(A,d,n=12):
 T=[X**0]+[0*X]*n
 R=T[:]
 W=[0*X]+A[1:]
 for j in range(1,n+1):
  T=mul(T,W,n)
  T=[v*fmpq(1+d-d*j,j*d)for v in T]
  for i,f in enumerate(T):R[i]+=f
 return R
def local(A,a,b):
 E=[comb(13,k)*(-A)**k for k in range(13)]
 T=mul(E,[X**0,13*A,a+91*A*A,b+13*A*a+455*A**3])
 return expn(T,2),expn(T,4)
def dsplit(a,r):
 m=(3*a-2)/16
 E=[comb(13,k)*(-m)**k for k in range(13)]
 T=mul(mul(E,[X**0,a-m]),[X**0,2*(a-1-m),(a-1-m)**2+r])
 return expn(T,2),expn(T,4)
def localchecks():
 x=md(X)
 z=0*X;o=X**0
 h,d=dsplit(X,39*X**8*(X-6))
 J=-2*x**8*(x*x+5*x-2);K=-3*x**8*(x-1)**3
 assert not md(h[9]/169*13) and md(h[10]/13)==J and md(h[11]/13)==K
 assert md(d[5])==5 and md(d[6])==-5 and md(h[2])==2
 v,_=dsplit(X,39*X**8*(X-6)+13)
 assert [md((v[j]-h[j])/13)for j in range(9,12)]==[7,11,8]
 assert J.gcd(K)==x**8 and (J-5).gcd(K)==(x-1)**3 and (J-5).gcd(x**5-1)==x-1
 assert not (J-5-2*(x-1)**3)%(x-1)**4
 h,d=dsplit(o,481*o)
 assert not md(h[9]/169) and md(h[11]/169)==4 and md(h[12]/13)==11
 assert (4*(1-x**2)+10*(1-x)**13*(24*x-2*(1+x))).gcd((x**5-1)//(x-1))==1
 H,D=local(X,o,z)
 H0,D0=local(z,o,z)
 b=-H[9]/10
 a=-(H[10]-H0[10])
 h,d=local(X,o+a,b)
 assert not md((h[9]-H0[9])/13) and not md((h[10]-H0[10])/13)
 p=-6*x**9-2*x**7+4*x**3
 v=-3*x**11+2*x**9-6*x**7+x**5-2*x**3
 u=5*x**10+8*x**8+3*x**4
 assert md((d[5]-D0[5])/13)==p and md((h[11]-H0[11])/13)==v and md((d[6]-D0[6])/13)==u
 Q5=(x**5-1)//(x-1)
 assert Q5.gcd(-20*x-20*(1+x))==1 and p.gcd(u)==x**3
 for c in (0,5,-5):
  target=(x-c)**(2 if c else 3)
  assert (p-p(c)).gcd(v-v(c))==target
  assert (p-p(c)).gcd(v**5-v(c)**5)==target
  if c:
   a=x**4*c
   assert Q5.gcd(2*(v(c)-x*v.compose(a))-(1+x)*(p(c)-p.compose(a)))==1
 for a,b,A,target in [(4,2,9,(11,1)),(4,2,8,(0,0)),(1,0,5,(5,3)),(1,0,-5,(8,10)),(1,0,0,(0,0))]:
  # linear responses to dW, coefficients of W^(alpha-1)*dW
  A0=1+a*X**2+b*X**3
  B=md(A0)
  cols=[]
  for U in (x**2,x**3,-x**4*(1-A*x)**12,12*x**5*(1-A*x)**11):
   T=B**6*U/2;L=B**9*U/4
   cols.append([int(L[5])]+[int(T[i])for i in (9,10,11)])
  assert tuple(int(nmod_mat([r[:k]for r in cols[:k]],13).det())for k in [3,4])==target
 print('finite triple local responses and moments PASS')
def critical():
 def times(a,b):
  return [sum((a[k]*b[j-k]for k in range(max(0,1+j-len(b)),min(len(a),j+1))),0*X)for j in range(len(a)+len(b)-1)]
 def residues(P):
  S=expn(P,2,25)
  B=expn(P,4,8)
  return [S[19]-S[17],S[21]-2*S[19]+S[17],sum(S[25-j]*B[j]for j in range(9))]
 def variation(q):
  P=[Q([Y16[j],q[j]])for j in range(32,-1,-1)]
  return [rd(y[1])for y in residues(P)]
 Y16=Y**16
 C1=variation(X**25);C2=variation(T-Gamma)
 assert C1==[7,6,6] and C2==[3,11,10]
 for a,t in [(3,9),(9,10)]:
  c=12*(1+a)
  V=times([X**0,Q([-3]),3+c*X,-1+(1-c)*X],[X**0,Q([3]),3+c*X,1+(c-a)*X])
  Z=residues(V)
  assert all(not f[0] and not rd(f[1]) and not rd(f[2]) and not rd(f[3])for f in Z)
  U=[rd(f[4]+9*f[1]/13)for f in Z]
  assert int(nmod_mat([C1,C2,U],13).det())==t
 print('triple-infinity, both ramified boundary rows PASS')
def shape():
 from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx
 T=fmpq_mpoly_ctx.get(('a','b','c','z'))
 a,b,c,z=T.gens()
 def root(d):
  V=3*a*z+(3*a*a+b)*z**2+(a**3+a*b+c)*z**3
  t=1+0*z;h=t
  for k in range(1,11):
   t=T.from_dict({i:q for i,q in (V*t).to_dict().items() if i[3]<=10})*fmpq(1+d-d*k,k*d)
   h=h+t
  return h
 R=nmod_mpoly_ctx.get(('a','b','c'),13)
 def sub(f,n):return R.from_dict({m[:3]:rd(q)for m,q in f.to_dict().items()if m[3]==n})
 h,d=root(2),root(4)
 a,b,c=R.gens()
 assert sub(h,9)==10*c*(b**3+10*c*c) and sub(h,10)==3*(a*c+7*b*b)*(b**3+10*c*c)
 assert sub(d,5)==-b*c and sub(d,6)==a*b*c+3*b**3+6*c*c
 print('triple classification local roots PASS')

def fifth_layer():
 from audit_182_even import setup,analytic,mul,mon,add
 l,z=setup('lambda','z',Q=True)
 o=l*0; i=o+1
 A=[-i-z+6*z*z,3+z,-3*i,i]
 B=[i+l*z-6*l*l*z*z,3+l*z,3*i,i]
 N=mul(A,B)
 F,j,e,q,L,S,D=analytic(mul(mon(26),N))
 x=md(X); p=1+x+x*x+x**3+x**4
 def at(f,k):
  return P([rd(f[a,k])for a in range(12)],13)%p
 def first(f):
  assert all(not at(f,k) for k in range(5))
  out=at(f,5)
  for k in range(12):
   out+=rd(9*f[k,0]/13)*x**k
  return out%p
 assert first(L[4])==6 and first(L[2])==12
 assert not first(F[2])
 n=at(N[3],1)
 assert n==2*(1-x)
 assert at(D[5],1)==n/4 and at(D[3],1)==-n/2
 assert not at(e[1],1) and at(e[2],1)==-n
 assert not at(j[1],2) and at(j[1],3)==3*(1-x**3)
 assert at(j[2],3)==-2*at(j[1],3)
 assert (2*n).gcd(p)==1
 print('infinity critical 10ell=1 over cyclotomic algebra PASS')

if __name__=="__main__":
 shape();cols();localchecks();critical();fifth_layer()

