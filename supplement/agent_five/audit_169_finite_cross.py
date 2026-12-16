"""Independent checks for non-even residue charts. Uses only the arithmetic in audit_182."""
import audit_182 as A
from audit_182 import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def setup(*args):
 global O,I,R
 ret=init(*args)
 O,I,R=A.O,A.I,A.R
 return ret
def ext(m):
 k=m.degrees()[0]
 H=fmpz_mod_poly_ctx(13)
 p=H([int(m[(j,)+(0,)*(len(R.gens())-1)])for j in range(k+1)])
 assert p.is_irreducible()
 F=fq_default_ctx(modulus=p,var='x')
 a=F.gen()
 if k==1:a=F(-int(p[0]))/int(p[1])
 S=fq_default_poly_ctx(F)
 def cv(g,*v):
  hs=[S(a)]+list(map(S,v));vs=[[S(1)] for _ in hs];res=S(0)
  for k,z in g.to_dict().items():
   term=S(int(z))
   for i,j in enumerate(k):
    while len(vs[i])<=j:vs[i].append(vs[i][-1]*hs[i])
    term*=vs[i][j]
   res+=term
  return res
 return S,a,cv
def field_gcd(m,F):
 S,a,cv=ext(m)
 h=S(0)
 for g in F:h=h.gcd(cv(g,S.gen()))
 return h
def par(e,g):return [g[i]-e[i]*g[0] for i in (1,2)]
def conic(w,e):
 p,q,r=[par(e,v)for v in w]
 return det([p,r])**2-4*det([p,q])*det([q,r])
def smooth_level(m,P,Q,j,E,z0):
 # direct differentiation over F[eps]/eps^2. No variable eliminated.
 F,r,cv=ext(m)
 x=F.gen()
 z=-z0[0]/z0[1]
 b=r;c=-(1+2*r)/7
 assert z!=0 and cv(P[0],z)!=0 and cv(Q[0],z)!=0
 lm=cv(P[0],z)[0]/cv(Q[0],z)[0]
 assert c+3*b*b+2*b*c+b**3+10*c*c!=0
 oo,ii=A.O,A.I
 A.O,A.I=F(0),F(1)
 def row(idx):
  B0,C,Z,Y,G=[F(v)+int(i==idx)*x for i,v in enumerate((b,c,z,lm,0))]
  D=[C,B0,F(1),F(1)]
  def tr(p):return p.truncate(2)
  def tm(*P):
   ret=[F(1)]
   for W0 in P:ret=[tr(f)for f in mul(ret,W0)]
   return ret
  def inv(f):return F(1)/f[0]-x*f[1]/(f[0]**2)
  # D^{-1} truncated via Frob
  U=tr(4*C**26); invD=tm(*([D]*12),[inv(tr(C**13))/2])[:13]
  M=add(tm(D,D),tm([2*G],tm(D,invD)[13:]))
  Zinv=inv(Z)
  Wt=[tr(v*(Zinv**7))for v in W(-Z)]
  WM=tm(Wt,M)
  rhs=add([F(1)],tm([G],dif(tm([Y*inv(U)],WM),tm(invD,invD))[13:26]))
  V=tm(invD,rhs)[:13]
  S=add(mul(mon(13),D),tm([G],V))
  # Fourth root of actual input, using S and char. 13
  B=sqrt13(S)
  J=dif(tm(B,B),S)[7]
  H=[F(0) if k%2==0 else tr(Zinv**((k+1)//2))*((-1)**(12-(k-1)//2)*comb(12,(k-1)//2))/k for k in range(13)]
  Gs=dif(tm([U],V,V),tm([Y],add(WM,tm([G],H))))[:13]
  f,_,L=last(Gs,B)
  rows=[J]+f[3:]+par(proj(M,B),proj(mul(L,L),B))
  assert all(q[0]==0 for q in rows)
  return [q[1]for q in rows]
 jac=[row(j)for j in range(5)]
 A.O,A.I=F(0)[0],F(1)[0]
 assert det(jac)!=0
 A.O,A.I=oo,ii
 print('cubic first variation extension',m.degrees()[0],'PASS')
def squares():
 r,z=setup('r','z')
 found=[]
 for aa,b,c in [(I,r,-(1+2*r)/7),(2+r,1+2*r,r)]:
  D=[c,b,aa,I];M=mul(D,D);S=mul(mon(13),D)
  B=sqrt13(S);J=dif(mul(B,B),S);j=proj(J,B);E=proj(M,B)
  assert not J[7] and not (c**13)%gcd(par(E,j))
  V=power(D,24)[:13]
  K=[v//z**7 for v in mul(W(-z),M)[:13]]
  F,G=[last(x,B)for x in [V,K]]
  P,Q=F[0][3:],G[0][3:]
  assert not c**13%gcd(P)
  h=det([P,Q]); R1=[]
  for p,q in zip(P,Q):
   L=dif(scal(F[2],q),scal(G[2],p))
   R1.extend(par(E,proj(mul(L,L),B)))
  f=gcd([h.resultant(v,1) for v in R1]); assert f
  for m,k in f.factor()[1]:
   if not c%m:continue
   l=field_gcd(m,[h]+R1)
   if l.degree()==0:continue
   assert l.degree()==1 and aa==I
   smooth_level(m,P,Q,j,E,l)
   found.append(m.degrees()[0])
 assert sorted(found)==[5,46]
 for k in (6,10):
  b=k*r*r;D=[O,b,r,I];M=mul(D,D)
  V=add(mon(11,b),mon(12,-2*r));K=mul(W(-I),M)[:13]
  F,A0,w=s_cols(mul(mon(26),M),[V,K],keep=M)
  assert not F
  h=det(A0[3:])
  v=[w(cofs([row])) for row in A0[3:]]
  if k==6:assert gcd([h]+list(map(det,v)))==r**3
  else:
   assert A0[3][0]==5*r*r and gcd([h,A0[3][1],A0[4][1]])==r
   assert gcd([h]+[f for _,e,q in v for f in par(e,q)])==r**3
 R0,d,v=setup('r','d','v')
 D=[10+v,I,I]
 S=mul(power([R0**2/4+d,R0,I],7),D)
 B=sqrt13(S);J=dif(mul(B,B),S);rows=[J[7]]+proj(J,B)
 assert all(not f.subs({'v':0})%d**4 for f in rows)
 assert [int(f[0,0,1])for f in rows]==[6,0,0,0]
 assert [int(f[0,4,0])for f in rows]==[11,12,0,0]
 print('singular square and both linear obstructions PASS')
def quad():
 d,t,z=setup('d','t','z')
 M=mul([t,O,I],[t+d,I,I],[t+d,I,I]);S=mul(power([t,O,I],7),[t+d,I,I])
 B=sqrt13(S);J=dif(mul(B,B),S);F=J[7];E=proj(M,B);j=proj(J,B)
 assert F==11*d**4+6*d**3+4*d*d*t+10*d*d+12*d*t+10*t*t+6*t
 X=par(E,j)
 assert gcd([F.resultant(q,1)for q in X])==(d+3)**4 and X[0](-3,2,0) and F.subs({'d':-3})==10*t*(t-2)
 D=[mon(26),mon(27),mon(13),mul(mon(13),M),mul(dif(W(z),W(t)),M)]
 rows=[]
 for i,P in enumerate(D):
  A0,_,L=last(quo(P,S)[1],B)
  f=A0+L
  if i==4:
   assert all(not u%(z-t)**8 for u in f)
   f=[u//(z-t)**8 for u in f]
  rows.append(f)
 A0=[list(q)for q in zip(*rows)][:5]
 h=det(A0)
 f=t*t*(t+d*d)**6
 assert not h%f
 h=h//f
 def modF(u):return (u.compose(t,d,z)%F.compose(t,d,z)).compose(t,d,z)
 h=modF(h);qs=[]
 for i in range(5):
  v=cofs(A0[:i]+A0[i+1:])
  L=[modF(x)for x in summ(v,rows)[5:]]
  qs.extend([modF(x)for x in par(E,proj(mul(L,L),B))])
 q=gcd([modF(h.resultant(v,2)).resultant(F,1) for v in qs])
 assert q==(d+10)**2*(d+3)**16*(d+7)**16*(d*d+5*d+1)**48*d**153
 found=[]
 for m,_ in q.factor()[1]:
  S0,a,cv=ext(m);y=S0.gen()
  H=cv(F,y,0)
  assert H.degree()==2
  roots=H.roots()
  assert sum(k for _,k in roots)==2
  for b,_ in roots:
   if b==0 or b+a*a==0:continue
   g=cv(h,b,y)
   for p in qs:g=g.gcd(cv(p,b,y))
   if g.degree()==0: continue
   assert g==y+1 and a==3 and b==-2
   found.append(1)
 assert found==[1]
 J0=nmod_mat([[int(v(3,-2,-1))for v in row]for row in A0],13)
 assert J0.rank()==4 and (J0*nmod_mat(5,1,[0,-2,6,-6,1],13)).rank()==0
 print('regular quadratic reduction PASS')
 y,=setup('a')
 a0=[1,-2,0,-1,0,-2,6,-6];v=[3,11,11,3,10,0,11,1]
 def dual(V):
  b,t,u,z,p,q,a,k=[I*c+y*r for c,r in zip(a0,V)]
  U=[t,u,I];D=[b,I,I]
  M=mul(U,D,D);S=mul(power(U,7),D)
  B=sqrt13(S)
  K=dif(dif(W(z),W(t)),scal(mul(mon(1),power([t,O,I],12)),u))
  K=dif(K,scal(mul(mon(2),power([t,O,I],11)),6*u*u))
  T=add(add(add(mon(26,p),mon(27,q)),mon(13,a)),mul(add(K,mon(13,k)),M))
  Fs,_,L=last(quo(T,S)[1],B)
  rows=[dif(mul(B,B),S)[7]]+Fs+par(proj(M,B),proj(mul(L,L),B))
  assert all(f[0,]==0 for f in rows)
  return rows
 J=nmod_mat([[int(f[1,])for f in dual([int(i==j)for i in range(8)])]for j in range(8)],13).transpose()
 assert J.rank()==7 and (J*nmod_mat(8,1,v,13)).rank()==0 and all(J[4,i]==J[6,i]for i in range(8))
 u=dual(v)
 assert (u[6]-u[4])%y**3==4*y*y
 print('regular quadratic second variation PASS')
 b,z=setup('b','z')
 m=b*b+2*b+7;t=3*b+11;s=t-b
 D=[b,I,I];U=[t,O,I];M=mul(U,D,D);S=mul(power(U,7),D)
 B=sqrt13(S);E=proj(M,B)
 assert not (s*s+t)%m and not (s*s+s+b)%m
 assert par(E,proj(dif(mul(B,B),S),B))[0]%m
 def polar(i):
  u,r=quo(mul(S,S),power([-s,I],i));assert not any(x%m for x in r)
  return [x%m for x in u]
 V=[mon(26),mon(13),mul(mon(13),M),mul(dif(W(z),W(t)),M),polar(9),polar(10)]
 F,A0,w=s_cols(None,V,S,M)
 assert not F%m
 lm=[v%m for v in cofs([[f%m for f in row]for row in A0])]
 _,M0,Q=w(lm)
 S0,a,cv=ext(m)
 g=S0(0)
 for p in par(M0,Q):g=g.gcd(cv(p%m,S0.gen()))
 assert g==(S0.gen()-(3*a+11))**16
 print('quadratic collision PASS')
def endpoints():
 a,b=setup('a','b')
 Y=[-I,O,I];M=mul(Y,[b,a,I],[b,a,I]);S=mul(power(Y,7),[b,a,I]);B=sqrt13(S)
 E=proj(M,B)
 def polar(s,i):
  u,r=quo(mul(S,S),power([-I*s,I],i));assert not any(r)
  return u
 H=dif(mon(26),[I])
 V=[H,mul(mon(1),H),mon(13),mul(mon(13),M),polar(1,8),polar(-1,8)]
 F,A0,W0=s_cols(None,V,S)
 assert not F%a; f=F//a
 D=(1+b+a)*(1+b-a);v=cofs(A0);g=gcd(v)
 assert g==-D
 v=[q//g for q in v]
 w=W0(v)
 def rd(z):return (z.compose(b,a)%f.compose(b,a)).compose(b,a)
 R=rd(conic(w,E))
 q=f.resultant(R,1);assert q
 j,e,k=w
 d0=rd(det(w));d1=rd(v[3]*det([j,E,k]))
 def powmod(u,n):
  s=I
  for _ in range(n):s=rd(s*u)
  return s
 W1=rd(powmod(d0+d1,8)*powmod(rd(v[4]),13)-powmod(d0-d1,8)*powmod(rd(v[5]),13))
 exc=[a*a+5*a+1,a*a+8*a+1]
 for r in (v[3],v[4],v[5],v[4]-v[5],W1):
  x=q.gcd(f.resultant(rd(r),1))
  assert x and not a**260*exc[0]**28*exc[1]**28%x
 for m in exc:
  G=field_gcd(m,[f,R])
  assert G.degree()==1 and field_gcd(m,[f,R,D])==G
 print('endpoints smooth and order-13 cancellation PASS')
 # Work in F_(13^2) for the remaining rank test
 m=exc[1]
 assert F.compose(a,-a-1)%m==0
 def sub(T):return [t.compose(a,-a-1)%m for t in T]
 V=[H,mon(13),polar(1,9),polar(1,10),polar(1,11),polar(-1,8),polar(1,13)]
 F,A0,w=s_cols(None,list(map(sub,V)),sub(S))
 A0=[[f%m for f in row]for row in A0]
 def kernel(k):
  u=cofs([r[:k]+r[k+1:]for r in A0]);u.insert(k,O)
  return [v%m for v in u]
 for k in range(7):
  assert conic(w(kernel(k)),sub(E))%m
 u=kernel(4);v=kernel(5)
 assert u[5] and v[4]
 rr=w([q+b*p for q,p in zip(u,v)])
 G=field_gcd(m,[det(rr)%m,conic(rr,sub(E))%m])
 assert G.degree()==0
 print('seven endpoint collision directions PASS')
if __name__=='__main__':
 squares();quad();endpoints()

