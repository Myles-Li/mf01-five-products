"""Independent 182 traces. Increasing coefficients, complete long division and dual numbers.
Run from MF-01 with PYTHONPATH=tmp/deps; no import of the original proving scripts."""
from flint import nmod_mpoly_ctx, fmpq_mpoly_ctx, fmpq, nmod_mat, fmpq_poly, nmod_poly
from math import comb
from itertools import combinations
if not __debug__: raise RuntimeError('enable asserts')
def init(*names,Q=False):
 global R,O,I
 R=(fmpq_mpoly_ctx.get(names) if Q else nmod_mpoly_ctx.get(names,13))
 O=R.gen(0)*0; I=O+1
 return R.gens()
def add(P,Q):
 return [(P[i]if i<len(P)else O)+(Q[i]if i<len(Q)else O)for i in range(max(len(P),len(Q)))]
def scal(P,k):return [k*p for p in P]
def mon(j,c=None):return [O]*j+[I if c is None else c]
def mul(*P):
 A=[I]
 for B in P:
  H=[O]*(len(A)+len(B)-1)
  for i,a in enumerate(A):
   if a:
    for j,b in enumerate(B):
     if b:H[i+j]+=a*b
  A=H
 return A
def power(P,n):
 if n==0:return [I]
 if n==1:return P
 K=power(P,n//2)
 return mul(K,K,P if n%2 else [I])
def quo(F,G):
 assert G[-1]==I
 H=F[:];d=len(G)-1;Q=[O]*(len(H)-d)
 for k in range(len(H)-d-1,-1,-1):
  Q[k]=H[k+d]
  for j,b in enumerate(G):H[j+k]-=Q[k]*b
 assert not any(H[d:])
 return Q,H[:d]+[O]*(d-len(H))
def dif(P,Q):return add(P,scal(Q,-1))
def sqrt13(F):
 # At infinity (1+p)^1/2=(1+p)^7/(1+p^13)^1/2
 h=F[::-1]
 n=len(F)//2
 V=[I]
 for _ in range(7):V=mul(V,h)[:n+1]
 for i in range(13,n+1):V[i]-=h[1]**13*V[i-13]/2
 S=V[::-1]
 assert not any(dif(mul(S,S),F)[n:])
 return S
def proj(V,B):
 V=V+[O]*(9-len(V))
 return [V[k]-B[k]*V[8] if k!=3 else V[3]-B[3]*V[8]-B[7]*(V[4]-B[4]*V[8])/2 for k in (6,5,3)]
def last(G,B):
 G=add(G,[O]*16)
 L,E=quo(G[:13],B)
 L[0]=O
 v=[G[k]for k in (15,14,13)]+[L[3]-B[7]*L[4]/2,E[7]]
 return v,proj(E,B),L
def sqbases(P):
 S=sqrt13(P);B=sqrt13(S);J=dif(mul(B,B),S)
 return S,B,J[7],proj(J,B)
def checkbase(P):
 S,B,J7,j=sqbases(P);G=dif(mul(S,S),P)
 v,e,L=last(G,B)
 return [J7]+v,j,e,proj(mul(L,L),B),L,S,B
def det(A):
 if len(A)==1:return A[0][0]
 if len(A)==2:return A[0][0]*A[1][1]-A[0][1]*A[1][0]
 return sum(((-1)**j*f*det([r[:j]+r[j+1:]for r in A[1:]])for j,f in enumerate(A[0]) if f),O)
def cofs(M):
 return [(-1)**j*det([r[:j]+r[j+1:]for r in M])for j in range(len(M)+1)]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),O)
def summ(lm,P):return [dot(lm,h)for h in zip(*P)]
def s_cols(P,V,S=None,keep=None):
 if S is None:
  S,B,J7,j=sqbases(P)
 else:
  B=sqrt13(S)
  J=dif(mul(B,B),S);j=proj(J,B);J7=J[7]
 rows=[last(quo(W,S)[1],B)for W in V]
 A,E,L=map(list,zip(*rows));A=[list(q)for q in zip(*A)]
 def witness(z):
  l=summ(z,L)
  return j,proj(keep,B) if keep is not None else summ(z,E),proj(mul(l,l),B)
 return J7,A,witness
def gcd(L):
 g=O
 for f in L:g=g.gcd(f)
 return g
def tests_two(P,V,keep=None,modulus=None):
 J7,A,w=s_cols(P,V,keep=keep)
 assert not J7 and all(not f for row in A[:3]for f in row)
 h=det(A[3:])
 if modulus is not None:return h, [w(cofs([row]))for row in A[3:]]
 return gcd([h]+[det(w(cofs([row])))for row in A[3:]])
def W(t):return [O if j%2 or j==0 else comb(13,j//2)//13*t**(13-j//2)for j in range(25)]
def square():
 a,b,c=init('a','b','c')
 D=[c,b,a,I]
 assert sqbases(mul(mon(26),D,D))[2]==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
 r,=init('r')
 for h,z in [(-3*I,r),(r,-(r*r+10*r+2)/2),(2*r-1,r*r-2*r),(r-2,1-2*r)]:
  c=-1-h-z;D=[c,z,h,I];M=mul(D,D)
  P=mul(mon(26),M)
  V=power(D,24)[:13];K=mul(W(-I),M)[:13]
  g=tests_two(P,[V,K],M)
  assert g and not c**40%g
 for h,z,c in [(I,r,-(1+2*r)/7),(2+r,1+2*r,r),(I,O,11*I),(I,O,9*I)]:
  D=[c,z,h,I];M=mul(D,D);P=mul(mon(26),M)
  V=add(power(D,24)[:13],scal(M,c**22))
  if z:
   for pair in ([mon(12),V],[mon(12),mon(11)]):
    g=tests_two(P,pair)
    assert g and not c**13%g
  else:
   for v in [mon(10),V]:
    J,A,w=s_cols(P,[mon(12),mon(11),v]);assert not J
    t=cofs(A[3:]);assert any(t)
    j,e,q=w(t)
    if not det([j,e,q]):
     assert c==9 and j[0]==q[0]==O and e[0] and j[2] and q[2]
 for h in (-3,5,-2):
  z=-1-h;D=[O,I*z,I*h,I];M=mul(D,D)
  J,A,w=s_cols(mul(mon(26),M),[add(mon(11,I*z),mon(12,-2*h*I)),mul(W(-I),M)[:13]])
  assert not J and det(A[3:])
 print('ordinary cubic squares and finite C=0 PASS')
def generic():
 a,t=init('a','t')
 for mode in range(3):
  d,b,u,Z=[(a,-1-a,t,I),(I,a,t,O),(a,t,-I,I)][mode]
  D=[b,d,I];U=[u,O,I];M=mul(U,D,D)
  S=mul(power(U,7),D)
  P=mul(mon(26),M)
  assert not any(dif(mul(S,S),P)[7:])
  high=dif(mon(26),[Z])
  V=[high,mul(mon(1),high),mon(13)]
  if mode<2:
   V+=[mul(mon(13),M),mul(dif(W(-Z),W(u)),M)]
  else:
   V+=[mul(dif(mon(13),[I]),M),quo(S,[I,I])[0]]
  F,A,w=s_cols(None,V,S,M if mode<2 else None)
  f=F if mode==1 else F//a
  if mode!=1:assert F==a*f
  K=det(A)
  h=[a*t**2*(t+1)**14*(t+(a+1)**2)**6,t**10*((a-t)**2+t)**6,(a+t+1)**6*(a-t-1)**7][mode]
  assert K and not K%h
  d=K//h
  r=f.resultant(d,1)
  L=[]
  for i in range(5):
   z=cofs(A[:i]+A[i+1:])
   D=det(w(z));L.append(D)
   r=r.gcd(f.resultant(D,1))
   if r==I:break
  if mode<2:
   assert r and not (a**10*(a+1)**5)%r
   if mode==1:
    assert not (a**10)%r
    assert f.subs({'a':0}).gcd(d.subs({'a':0}))==t
    assert f.resultant((a-t)**2+t,1)==3*a*a*(a*a+2*a+7)
    assert f(0,-1)
   else:
    assert f.subs({'a':-1}).gcd(d.subs({'a':-1}))==t
    assert f.compose(a,-(a+1)**2)==2*a**4*(a+1)**2*(a*a+a+2)
  else:
   assert r==I and gcd([q.subs({'a':0}) for q in [d]+L])==I
   for s in (1,-1):assert F.compose(a,s*a-1)==4*a**5*(a*a-8*s*a+1)
  print('coprime quadratic',mode,'PASS',r,flush=True)

def collision():
 a,=init('a')
 for mode,(d,b,u,Z,s,p) in enumerate([
  (a,-a-1,-(a+1)**2,I,-a-1,a*a+a+2),
  (I,a,3*a+11,O,2*a+11,a*a+2*a+7),
  (a,a-1,-I,I,-I,a*a-8*a+1),
  (a,-a-1,-I,I,I,a*a+8*a+1)]):
  assert not (s*s+u)%p and not (s*s+s*d+b)%p
  assert all(p(j) for j in range(13))
  D=[b,d,I];U=[u,O,I];M=mul(U,D,D)
  S=mul(power(U,7),D)
  def polar(t,k):
   Q,F=quo(mul(S,S),power([-t,I],k))
   assert not any(v%p for v in F)
   return [q%p for q in Q]
  def test(V):
   F,A,w=s_cols(None,V,S,M if mode<2 else None)
   assert not F%p
   A=[[q%p for q in row] for row in A]
   if len(V)==5:
    assert det(A)%p
   else:
    q=[h%p for h in cofs(A)]
    assert any(q)
    assert det(w(q))%p
  V=[dif(mon(26),[Z]),mon(13)]
  if mode<2:
   test(V+[mul(mon(13),M),mul(dif(W(-Z),W(u)),M),polar(s,9),polar(s,10)])
  elif mode==2:
   test(V+[polar(s,i)for i in [9,10,11,13]])
  else:
   for y in [s,-s]:test(V+[polar(s,9),polar(s,10),polar(-s,8),polar(y,13)])
   test(V+[polar(s,9),polar(-s,8),mul(mon(13),M)])
 b,c=init('b','c')
 U=[I,b,c]
 h=power(U,7)
 assert h[9]==8*b*(b*b+2*c)*(b*b-4*c)*c*c and h[10]==9*(b*b+7*c)*(b*b-4*c)*c**3
 print('collision columns PASS')
def inner_sq():
 # Direct Newton solve in Z/(13^3)[eps]/eps^3 with weights 1,2
 x,y=init('x','y',Q=True)
 def tr(q):return R.from_dict({k:v for k,v in q.to_dict().items() if k[0]+2*k[1]<=2})
 def red(q,k):
  return [int(c.p)*pow(int(c.q),-1,13**k)%13**k for c in q.coeffs()]
 N=[I,x,y]
 phi=mul(power([-I,O,I],13),N)+[O]*4
 for k in range(13):phi[2*k+1]-=2*(I+x+y)*fmpq(13*(-1)**(12-k)*comb(12,k),2*k+1)
 S=[-I]+[O]*12+[I]+[O]*3
 # Picard for linear operator 2(X^13-1) in local degree.
 for _ in range(6):
  F=[tr(f)for f in dif(mul(S,S),phi)]
  d=F[13:30]
  for j in (0,1,2,3):d[j]+=d[j+13]
  S=[s-w/2 for s,w in zip(S,d)]
  # cap at 13^3
  S=[R.from_dict({q:int(v.p)*pow(int(v.q),-1,2197)%2197 for q,v in h.to_dict().items()}) for h in S]
 F=[tr(f)for f in dif(mul(S,S),phi)]
 assert all(not any(red(f,3))for f in F[13:30])
 out=[]
 for j in range(3,13):
  w=[]
  for i,e in enumerate([(0,0),(1,0),(0,1),(2,0)]):
   q=F[j][e]/(169 if i==0 else 13)
   w.append(int(q.p)*pow(int(q.q),-1,13)%13)
  out.append(w)
 assert out[::-1][:3]==[[5,9,6,6],[4,10,0,10],[8,3,9,5]]
 print('inner square 13^2 layers PASS')

def inner():
 r,t=init('r','t')
 h=power([I,r,t],7)
 # For 14th root inverse series mod 13, extend to v^14
 corr=[I]+[O]*12+[-r**13/2]
 L=mul(h,corr)[:15][::-1]
 G=mul(L,L)
 assert G[13]==8*r**13*(r*r-4*t) and not G[12] and G[11]==6*r**13*(r*r-4*t)**2
 for b in [6,10]:
  V=mul(mon(14),[b*I,I,I])
  B=sqrt13(V)
  assert det([last(mon(k),B)[0][-2:]for k in [12,11]])
 y=fmpq_poly([0,1])
 for a,b,z,v in [(0,1,0,5),(0,-1,1,0),(2,1,0,0),(-2,1,1,7)]:
  q=y*y+a*y+b
  P=(y*y-z*z)**13*q-2*z*q(z)*((y*y-z*z)**12*13).integral()
  L=y**14
  for j in range(13,-1,-1):L+=y**j*(P-L*L)[14+j]/2
  c=(L*L-P)[12]/13
  assert int(c.p)*pow(int(c.q),-1,13)%13==v
 yy=power([-I,O,I],7)
 assert det([[f[j]for j in (12,11)]for f in [quo(yy,[I,I])[0],quo(mul(dif(mon(13),[I]),[-I,O,I]),yy)[1]]])
 print('double zero inner PASS')
def quartic():
 a,b,c,p=init('a','b','c','p')
 N=add(add(power([a,I],4),scal(power([a,I],2),p)),[b*a+c,b])
 L=sqrt13(mul(mon(26),N))
 H=mul(L,L)
 J=p**4*c+3*p**3*b**2+5*p**2*c**2+9*p*b**2*c+4*b**4+3*c**3
 assert H[12]==6*(p**3+3*p*c+7*b**2)*J
 assert H[10]-(6*a*b+7*c+8*p*p)*H[14]-a*a*H[12]==5*(p*p*c+4*p*b*b+5*c*c)*J
 assert not H[14].compose(a,4*a**3+2*a*p,3*a**4+a*a*p,p)
 assert H[14]-H[14].subs({'a':0})==a**13*b
 assert H[9].subs({'b':0,'c':0})==12*a**13*p**4
 h=H[14].subs({'p':0});k=H[12].subs({'p':0})
 assert h==a**13*b+11*b**4*c+8*c**4 and k==12*b*b*(b**4+4*c**3)
 assert h.subs({'a':1}).resultant(k,2)==b**11*(b-4)**13
 u,z=init('u','z')
 M=mul(mon(4),[I,2*I,I]);S=mul(mon(15),[I,I]);B=sqrt13(S)
 J=proj(dif(mul(B,B),S),B);assert J==[O,O,I]
 K=mul(M,W(-z))[:13]
 # strip z^7
 K=[q//z**7 for q in K]
 for d in [I,O]:
  V=[O]*9+[d,d*(11+8*u),d*(3+u),d*(9+12*u+12*u*u+2*u**3)+1-d]
  X,Y=[last(P,B) for P in [V,K]]
  P,Q=X[0][3:],Y[0][3:];h=det([P,Q])
  assert gcd(P)==I and gcd(Q)==z*z
  eq=[]
  assert proj(M,B)==[I,2*I,3*I]
  for p,q in zip(P,Q):
   L=dif(scal(X[2],q),scal(Y[2],p))
   s,t,v=proj(mul(L,L),B)
   for r in (t-2*s,v-3*s): eq.append(h.resultant(r,0) if d else r)
  test=gcd(eq if d else [h]+eq)
  assert test and not z**50%test
  print('quartic finite',test)
 for p,q in [(I,u),(O,I)]:
  G=[O]*9+[p,q]+[O]*2
  v=last(G,B)[0][3:]
  A,C=[last(mon(k),B)[0][3:]for k in (11,12)]
  G[11]=-det([v,C])/int(det([A,C])(0,0));G[12]=-det([A,v])/int(det([A,C])(0,0))
  K,E,L=last(G,B);assert not any(K)
  Q=proj(mul(L,L),B)
  assert gcd([det([J,E,Q]),4*E[0]**2*Q[2]-4*E[0]*Q[0]*E[2]+Q[0]**2])==I
 print('quartic infinity 4 rows, inner shape PASS')
def iqcols():
 t,=init('t')
 def test(V,S,low):
  M=[quo(v,S)[1][low:15]for v in V]
  D=gcd([det([[m[j]for j in ids]for m in M])for ids in combinations(range(15-low),len(V))])
  return D
 for r,u,z,low,expected in [(I,t,O,9,t**10*(t+1)**6),(I,t,-I,9,t*t*(t+1)**14),(O,I,O,9,I),(2*I,2*I,O,11,I),(2*I,2*I,2*I,11,I)]:
  M=mul([u,O,I],[r,I],[r,I]);S=mul(power([u,O,I],7),[r,I])
  v=[mon(26),mon(13),mul(mon(13),M),mul(dif(W(-z*z),W(u)),M)]
  assert test(v,S,low)==expected
 for r,u,z,low in [(t,-I,I,9),(2*I,2*I,t,11)]:
  M=mul([u,O,I],[r,I],[r,I]);S=mul(power([u,O,I],7),[r,I])
  v=[mon(26),mon(13),quo(S,[z,I])[0],mul(dif(mon(13),[z**13]),M)]
  D=test(v,S,low)
  assert (D==(r+1)**6*(r-1)**7 if low==9 else D.gcd(z*z+2)==1)
 for s,z in [(I,O),(-I,I),(I,I)]:
  S=mul(power([-s,I],8),power([s,I],7));M=mul(power([-s,I],3),[s,I])
  def polar(s,k):return quo(mul(S,S),power([-s,I],k))[0]
  V=[mon(13),polar(s,9),polar(s,10)]
  if not z:V.extend([mul(mon(13),M),mul(W(-I),M)])
  elif s==-I:V.extend([polar(s,11),polar(s,13)])
  else:
   V.extend([polar(-s,8),mul(mon(13),M)])
   assert test(V[:2]+V[3:],S,11)==I
  assert test(V,S,9)==I
 D=[-1-t,t,I]
 V=power(D,24)[:13];K=mul(D,D,W(-I))[:13]
 assert gcd([V[i]*K[j]-V[j]*K[i]for i,j in combinations(range(9,13),2)])==(t+1)**13
 assert not V[12](-2) and K[12](-2)==4
 assert V[10]==11*(t+2)**10*(t+1)**14 and V[9](-2)
 D=[O,-I,I];K=mul(D,D,W(-I))[:13]
 assert -2*K[11]+K[12]
 A=power([I,I],11);A=[q/2 for q in A+[O]]; C=mul(A,mul(A,A)[13:])[:13]
 assert not mul(A,C)[12]
 B=sqrt13(mul(mon(15),[I,I]))
 assert det([last(H,B)[0][3:] for H in [[O]*9+[I,-2*I,3*I,-4*I],mon(12)]])
 print('quartic infinity combinations PASS')

def quartic_low():
 r,d=init('r','d')
 def cut(q):return R.from_dict({k:v for k,v in q.to_dict().items()if 3*k[0]+k[1]<=11})
 def sq(Q,i):
  return sum((Q[k]*Q[i-k]for k in range(max(0,i-len(Q)+1),min(i+1,len(Q)))),O)
 def eq(Z):
  W=Z[:11]+[d,Z[11],Z[12],2*I,I,r]
  S=[O]*7+[r**(15-j)*W[j]for j in range(7,16)]+[I]
  # f9 resolution needs two extra powers of r before division
  B=[O]*8+[I]
  for k in range(7,-1,-1): B[k]=(S[k+8]-sq(B,k+8))/2
  J=sq(B,7)-S[7]
  assert not J%(r*r)
  return [cut(sq(W,i))for i in range(14,26)]+[cut(J//r**2)]
 Z=[O]*12+[I]
 W0=Z[:11]+[O,O,I,2*I,I,O]
 A=nmod_mat([[int((2*W0[i-j])(0,0))if 0<=i-j<=16 else 0 for j in list(range(11))+[12,13]]for i in range(14,26)]+[[0]*12+[12]],13).inv()
 for i in range(13):
  F=eq(Z)
  if not any(F):break
  Z=[Z[j]-sum((int(A[j,k])*v for k,v in enumerate(F)),O) for j in range(13)]
 assert not any(eq(Z))
 W=Z[:11]+[d,Z[11],Z[12],2*I,I,r]
 E=[9*r**3*d*d+12*r*r*d**5+12*r*d**8+2*d**11,3*r*r*d*d+r*d**5,11*r*d*d+8*d**5,d*d]
 for j,e in enumerate(E):
  q=cut(sq(W,12-j))
  assert not q%(d*d)
  assert not R.from_dict({k:v for k,v in (q-e).to_dict().items() if 3*k[0]+k[1]<=11-3*j})
 print('quartic finite second scaling PASS')

if __name__=="__main__":
 square();generic();collision();inner_sq();inner();quartic();iqcols();quartic_low()

