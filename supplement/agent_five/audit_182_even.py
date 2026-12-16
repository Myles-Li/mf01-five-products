"""Independent even-family checks, using the arithmetic of audit_182."""
from audit_182 import *
def setup(*a,Q=False):
 global O,I,R
 x=init(*a,Q=Q);O=0*x[0];I=1+O;R=x[0].context()
 return x
def col(V):
 F,j,e,q,L,S,B=V
 return F[:2]+F[3:]+[C[k] for k in [1,2]for C in (j,e,q)]+[L[1],B[5],B[3]]
def mono_base(a,b,c):return [c,O,b,O,a,O,I]
def gradient(a,b,c,Z=0,chart=None):
 N=mono_base(a,b,c)
 P=add(mul(mon(26),N),scal(N,-Z))
 F,j,e,q,L,S,B=checkbase(P)
 y=R.gen(1)
 def du(V):
  G=checkbase(add(P,scal(V,y)))
  return [f.derivative(1).subs({'h':0})for f in col(G)]
 Y=[-I,O,I]
 if chart is None:
  D={i:du(mon(32-i)) for i in [3,5,7,9,11,13,19]}
  D[0]=du(mul(mon(13),N))
  D[1]=du(add(mul(mon(13),N),mon(13,c)))
 else:
  Q=[mul(mon(1),power(Y,14)),mul(mon(1),power(Y,13)),mon(13),mul(mon(1),power(Y,12)),mul(mon(13),N)]
  if chart==2:Q[-1]=mul(mon(1),power(Y,11))
  D=[du(x) for x in Q]
 return D,[x[0]for x in (j,e,q)],F[2]
def nullrows(D):
 A=[v[:5]for v in D]; h=det(A)
 return h,[cofs([list(row) for j,row in enumerate(zip(*A)) if j!=i])for i in range(5)]
def regular():
 a,h=setup('r','h')
 b=-(a*a+10*a+2)/2
 D,X,y=gradient(a,b,-1-a-b,1,1)
 assert not y
 d,G=nullrows(D)
 def delta(w):
  v=summ(w,D)
  return det([X,v[5:8],v[8:11]])
 g=gcd([d]+[delta(w)for w in G])
 assert g and not (a*(a+3))**17%g
 v=[1,1,11,0,0]
 assert all(not f(0,0) for f in summ(v,D)[:5]) and any(t(0,0)for w in G for t in w)
 e=[int(f(0,0))for f in summ(v,D)[5:11]]
 assert e==[8,4,2,0,1,0] and [int(f(0,0))for f in X]==[0,1,0]
 print('finite regular even PASS')
def vzero():
 a,h=setup('r','h')
 V,W=10*(a+1)**10,11*(a-2)*(a+1)**10
 for chart in [1,2]:
  D,(j,e,q),y=gradient(a-2,1-2*a,a,1,chart)
  assert not y and not q and j==3*(a+1)**5 and e==(a+1)**13
  d,G=nullrows(D)
  H,K=[(a+3)*(a**4+8*a**3+4*a*a+10*a+8)*a*a*(a+1)**15,(a+6)*(a*a+5*a+8)*(a+1)**21]
  target=H if chart==1 else K
  assert d and not d%target and not target%d
  assert gcd([d]+[w[4]for w in G])==(a+1)**15
  if chart==1:assert gcd([d]+[w[3]for w in G])==a*a*(a+1)**9
  vals=[summ(w,D)for w in G]
  g=gcd([d]+[w[11]for w in vals])
  f=gcd([d]+[(j*w[6]-e*w[5])*W-(j*w[9]-e*w[8])*V for w in vals])
  assert f and g and not (a+1)**22%f and not (a+1)**22*a*a%g
 S=mul(power([a,O,I],7),[-I,O,I]);B=sqrt13(S)
 M=mul([a,O,I],power([-I,O,I],2))
 F=mul(dif(Wfun(-I),Wfun(a)),M)
 T=last(quo(mon(26),S)[1],B)[0][1]
 G=last(quo(F,S)[1],B)[0][1]
 assert T==(a+1)**6 and G==2*(a+1)**9
 L=last(quo(dif(F,mon(26,2*(a+1)**3)),S)[1],B)[2]
 assert L[2]*V==L[4]*W and L[4] and not (a+1)**11%L[4]
 # w^13 t^2 check by explicit K1,K3 and Frobenius
 M=mul([a,O,I],power([h,O,I],2));S=mul(power([a,O,I],7),[h,O,I]);B=sqrt13(S)
 def vec(T):
  Z=last(quo(T,S)[1],B)[0]
  return Z[0],Z[3],Z[4]
 r=vec(mon(27))
 def rho(T):
  s=vec(mul(T,M))
  return [r[0]*s[k]-s[0]*r[k] for k in (1,2)]
 def K(j):
  return [I*(comb(13,(k+j)//2)*comb(k+j,j)*(-1)**(13-(k+j)//2+j)//13)if (k+j)%2==0 else O for k in range(27-j)]
 A=rho(K(1));assert all(not f%(h+1)**2 for f in A)
 A=[f//(h+1)**2 for f in A];U=rho(K(3));C=rho(mon(13,-2*I))
 assert all(not (u+3*v).subs({'h':-1}) for u,v in zip(U,A))
 assert det([A,C]).subs({'h':-1})==2*(a+3)*(a**4+8*a**3+4*a*a+10*a+8)*a*a*(a+1)**19
 assert det([A,U]).derivative(1).subs({'h':-1})==2*(a+6)*(a*a+5*a+8)*(a+1)**26
 print('finite V zero PASS')
Wfun=W
def exactroot(P):
 n=len(P)//2;S=[O]*n+[I]
 for i in range(n-1,-1,-1):
  S[i]=(P[i+n]-sum((S[j]*S[i+n-j]for j in range(i+1,n)),O))/2
 return S
def analytic(P):
 S=exactroot(P);B=exactroot(S);J=dif(mul(B,B),S);G=dif(mul(S,S),P)
 v,e,L=last(G,B)
 return [J[7]]+v,proj(J,B),e,proj(mul(L,L),B),L,S,B
def cf(f,k):
 return R.from_dict({(a,0):c for (a,b),c in f.to_dict().items() if b==k})
def mkcol(P,i):return [cf(f,i)for f in col(analytic(P))]
def uzero():
 v,h=setup('r','h',Q=True)
 Y=[-I,O,I];M=add(power(Y,3),scal(Y,v));P=mul(power(Y,13),M)
 H=[O]*26
 for k in range(13):H[2*k+1]=I*fmpq(13*(-1)**(12-k)*comb(12,k),2*k+1)
 Q=[mul(mon(1),power(Y,14)),dif(mul(mon(1),power(Y,13)),power(Y,13)),H,mul(mon(13),M)]
 cols=[mkcol(add(P,scal(V,h)),1)for V in Q]
 P2=add(P,add(scal(power(Y,15),-32*h+64*h*h),add(scal(mul(mon(1),power(Y,15)),32*h),add(scal(Q[1],28*h*v),scal(Q[0],-128*h*h)))))
 C=analytic(P2)
 for vec in C[:4]:assert all(not q%(h**3) for q in vec)
 cols.insert(3,[cf(f,3)for f in col(C)])
 assert cf(analytic(add(P,scal(power(Y,15),h)))[0][2],1)==-8960*v**4/32768
 T=[list(v) for v in zip(*cols)]
 blocks=[det(T[:5])]+[det(T[1:5]+[T[i]])for i in range(5,11)]
 minors=[det([T[i][:3]for i in ids])for ids in combinations(range(5),3)]
 v,h=setup('r','h')
 def strip(p):
  return R.from_dict({k:int(q.p)*pow(int(q.q),-1,13)%13 for k,q in p.to_dict().items()})
 h0=(v+8)*(v*v+3*v+10)
 assert gcd([strip(f) for f in minors])==v**5
 D,x,y,z,a,b,c=[strip(f/13)for f in blocks]
 assert D and not D%(v**8*h0) and not (v**8*h0)%D
 assert h0.gcd((x*c-z*a)**2-4*(x*b-y*a)*(y*c-z*b))==1
 print('finite U zero 11 rows PASS')
def tail():
 h,z=setup('r','h',Q=True)
 # Solve directly by division of monomials by translated (x^2-z^2)^13
 D=power([h*h-z*z,-2*h,I],13)
 psi=[O]
 for k in range(13):psi=add(psi,scal(power([-h,I],2*k+1),fmpq(13*comb(12,k)*(-1)**(12-k),2*k+1)*z**(24-2*k)))
 T={}
 for i in range(7):
  M,r=quo(mon(32-i),D);c=sum((m*(h+z)**k for k,m in enumerate(M)),O)
  P=dif(mul(D,M),scal(psi,2*z*c))
  for j in range(7,30):
   p=P[32-j]
   if j==13+i:p+=2*h**13
   if j==26+i:p-=h**26-z**26
   if j==19:p+=2*z**13*(h+z)**(6-i)
   p=p/13
   assert all(int(c.q)%13 for c in p.coeffs()) and all(sum(k)==j-i for k in p.monoms())
   T[j,i]=p
 assert T[7,6]==-2*(h+z/25)
 def red(c):return int(c.p)*pow(int(c.q),-1,13)%13
 mat=[[red(T[j,i](1,1)/(13 if i==6 else 1))for i in [6,4,2]] for j in [9,11,13]]
 assert mat==[[9,6,12],[1,1,12],[10,8,11]]
 assert all(red(T[j,6].derivative(0)(1,1))==0 for j in [9,11,13])
 assert all(red(T[j,6](1,1))==0 for j in [15,17])
 assert [red(T[7,i](1,1))for i in [4,2]]==[1,10]
 for j in range(9,30,2):
  if j==19:continue
  for i in [4,2,0]:
   d=det([[T[k,l] for l in [6,i]] for k in [7,j]])
   assert not d%(h*h)
   if j==9 and i==4:assert red(d[2,4])==1
  for i in (2,0):
   d=det([[T[k,l]for l in [6,4,i]]for k in [7,9,j]])
   assert not d%h**6
   if j==11 and i==2:assert red(d[6,9])==4
 x,=setup('r')
 A=[[R.from_dict({(k[0],):red(c) for k,c in T[j,i].to_dict().items()}) for i in [6,4,2]]for j in (7,9,11)]
 d=[det([A[0][:2],a[:2]])for a in A[1:]]
 assert d[0].gcd(d[1])==x*x*(x-1) and d[0].total_degree()==6
 p=x**8+12*x**7+12*x**6+5*x**5+2*x**4+6*x**3+x*x+x+9
 assert det(A)==x**6*(x-1)*p
 a,b,c=cofs(A[:2])
 assert all(p.gcd(v)==1 for v in (a,b,c,4*a*c-b*b))
 print('mixed-characteristic translated tail PASS')
def transverse():
 r,s=setup('r','h',Q=True)
 def layer(a,b,c):
  F,j,e,q,L,S,B=analytic(mul(mon(26),mono_base(a,b,c+s)))
  E=[F[2],L[4],L[2]]
  return [cf(f,0)/13 for f in E],[cf(f,1)for f in E]
 M,N=layer(2+r,1+2*r,r)
 U,Z=layer(I,2*r-3*r*r,(1-2*r)*r*r)
 r,h=setup('r','h')
 def strip(p):return R.from_dict({k:int(q.p)*pow(int(q.q),-1,13)%13 for k,q in p.to_dict().items()})
 assert [int(strip(p)(0,0))for p in U+Z]==[11,2,9,12,6,10]
 D=[strip(p)for p in N];K=[strip(p)for p in M]
 V=10*(r*r+3*r+6);W=11*(r+8)*(r*r+10*r+10)
 assert D[0]==12*(r-1)**6 and V.gcd(W)==1
 assert all(D[0]*K[j]-D[j]*K[0]==r**8*(r-1)**6*v for j,v in [(1,V),(2,W)])
 print('infinity even next layer PASS')
def infinite():
 r,h=setup('r','h')
 groups=[(3,5,7,0,19),(3,5,7,9,1),(3,5,7,9,11)]
 for shape in [0,1]:
  a,b,c=[(I,r,-(1+2*r)/7),(2+r,1+2*r,r)][shape]
  D,(j,e,q),F=gradient(a,b,c)
  assert not F
  for idx in groups:
   Z=[D[i]for i in idx]
   d,U=nullrows(Z)
   vals=[summ(w,Z)for w in U]
   if shape:
    assert j==3*(r-1)**5 and e==r**13 and not q
    V,W=10*(r*r+3*r+6),11*(r+8)*(r*r+10*r+10)
    tests=[[w[2]for w in U],[v[11]for v in vals],[(j*v[6]-e*v[5])*W-(j*v[9]-e*v[8])*V for v in vals]]
    for t in tests:
     g=gcd([d]+t)
     assert g and not (r*(r-1))**30%g
   else:
    g=gcd([d]+[det([[j,e,q],v[5:8],v[8:11]])for v in vals])
    assert g and not (r+4)**10%g
 for (a,b,c),sets in [((1,6,0),[(9,11,0),(9,0,19)]),((1,0,11),[(9,11,1)]),((8,0,6),[(9,11,1)])]:
  D,X,F=gradient(I*a,I*b,I*c)
  assert not F
  assert all(det([D[i][:5] for i in ids]) for ids in groups)
  for ext in sets:
   A=[D[i]for i in (3,5,7)+ext]
   z=cofs([list(w)for w in zip(*A)][:5])
   v=summ(z,A)
   if a!=8:assert det([X,v[5:8],v[8:11]])
   else:
    assert any(z) and z[2] and X==[2*I,6*I,O] and 2*v[6]-6*v[5]
    V,W=2,9
    assert (V*v[13]-W*v[12])*V**2*6+(V*v[9]-W*v[6])*(2*V*W-2*V**2)
 D,X,F=gradient(I,O,O)
 ids=(3,5,7,9,11,13,0,19)
 A=[D[i]for i in ids]
 M=[list(v)for v in zip(*A)]
 assert nmod_mat([[int(v(0,0))for v in D[i][:5]]for i in (3,5,0,19)],13).rank()==4
 assert X==[3*I,I,O]
 V,W=3,2
 for test in [0,1]:
  K=M[:5]
  if not test:K+=[[3*v[i+1]-v[i]for v in A]for i in (5,8)]
  else:K+=[M[11],[(V*v[13]-W*v[12])*V**2+(V*v[9]-W*v[6])*(2*V*W-10*V**2)for v in A]]
  z=cofs(K)
  assert z[5] and z[7]
 print('infinity odd tangent and projective kernels PASS')

if __name__=="__main__":
 regular();vzero();uzero();tail();transverse();infinite()

