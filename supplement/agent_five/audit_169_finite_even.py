"""Odd-direction audit after finite non-even exclusions, done by quotient differentials."""
import audit_182 as A
from audit_182 import *
from audit_182_even import exactroot
import audit_182_even as even
def setup(*args,Q=False):
 global R,I,O,X,Y
 v=even.setup(*args,Q=Q)
 R,I,O=even.R,even.I,even.O
 X=mon(1);Y=[-I,O,I]
 return v
def projD(V,dV,B,dB):
 d=dif(dV,scal(dB,V[8]));z=proj(d,B)
 z[2]-=dB[7]*(V[4]-B[4]*V[8])/2
 return z
def pad(P,n):return (P+[O]*n)[:n]
def tangent(P,exact=False):
 sqrt=exactroot if exact else sqrt13
 S=sqrt(P);B=sqrt(S);J=pad(dif(mul(B,B),S),9)
 G=dif(mul(S,S),P)
 L,E=quo(G[:13],B);L[0]=O;E=pad(dif(G[:13],mul(B,L)),9)
 Q=mul(L,L)
 def dotcol(V):
  dS,dG=quo(V,S)
  dG=scal(dG,-1)
  dS=pad(scal(dS,I/2),17)
  dB,dJ=quo(dS,B);dB=pad(scal(dB,I/2),9)
  dJ=pad(scal(dJ,-1),9)
  dL=quo(dif(dG[:13],mul(dB,L)),B)[0]
  dL[0]=O
  dE=pad(dif(dif(dG[:13],mul(dB,L)),mul(B,dL)),9)
  dQ=scal(mul(L,dL),2)
  f=[dJ[7],dG[15],dG[13],dL[3]-(dB[7]*L[4]+B[7]*dL[4])/2,dE[7]-dB[7]*E[8]-B[7]*dE[8]]
  return f+projD(J,dJ,B,dB)[1:]+projD(E,dE,B,dB)[1:]+projD(Q,dQ,B,dB)[1:]+[dL[1],dB[5],dB[3],dG[14],projD(J,dJ,B,dB)[0],projD(E,dE,B,dB)[0],projD(Q,dQ,B,dB)[0]]
 return dotcol,[proj(v,B)[0]for v in (J,E,Q)],B[6],G[14]
def minors(cols,keep=None):
 k=len(cols)
 for ids in combinations(range(len(cols[0])),k):
  if keep and not keep(ids):continue
  yield det([[v[i]for i in ids]for v in cols])
def clean(f,v):
 if not f:return O
 while True:
  g=f.gcd(v)
  if g==1:return f
  f=f//g
def elim(cols,exc):
 G=[clean(g,exc)for g in minors(cols)]
 F=G[0]; assert F
 return G,gcd([F.resultant(h,1)for h in G[1:]if h])
def dirs(N):
 return [mul(X,power(Y,14)),mul(X,power(Y,13)),mon(13),mul(X,power(Y,12)),mul(mon(13),N)]
def finite():
 a,b,c=setup('a','b','c')
 N=[c,O,b,O,a,O,I]
 _,_,_,F=tangent(mul(dif(mon(26),[I]),N))
 assert F==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
 a,b=setup('a','b')
 for mode in (0,1):
  r=b if mode==0 else -(a*a+10*a+2)/2;c=-(a**3+2*a*r)/7
  N=[c,O,r,O,a,O,I]
  fun,(j,e,q),_,f=tangent(mul(dif(mon(26),[I]),N))
  assert not j and not q and not f and e==9*(a+3)**13
  assert c+1+a+r==11*(a+3)*(a*a+10*a+2*r+2)
  V=dirs(N)
  if mode:
   K=[I*(comb(13,(k+3)//2)*comb(k+3,3)*(-1)**(13-(k+3)//2+3)//13) if k%2 else O for k in range(24)]
   V.append(mul(K,N))
  for k in (5,9):
   M=[w[:5]+w[k:k+2]for w in map(fun,V)]
   if mode:
    g=gcd(list(minors(M)))
    assert g and not (a+3)**40%g
   else:
    G,g=elim(M,(a+3)*(a*a+10*b))
    assert g and not (a*(a+3))**14%g
    h=gcd([r.subs({'a':0}) for r in G])
    assert h and not b*b%h
 print('affine surface all singularities included PASS')
def NL(t,s):return mul([t,O,I],[s,O,I],[s,O,I])
def pd(N):return mul(dif(mon(26),[I]),N)
def recover(t,s):
 N=NL(t,s)
 S=mul(power([t,O,I],7),[s,O,I]);B=sqrt13(S)
 u,v=[quo(W0,S)[1]for W0 in [mon(26),mul(dif(W(-I),W(t)),N)]]
 assert u[14]==(t-s)**6
 z=dif(scal(v,u[14]),scal(u,v[14]))
 return z[12],z[10]-B[6]*z[12]
def double():
 t,s=setup('t','s')
 N=NL(t,s)
 fun,(j,e,q),B6,f=tangent(pd(N))
 assert not f and not q and e==(t+1)**13 and j==3*(t-s)**5
 D=list(map(fun,dirs(N)))
 large=[r[:5]+[e*r[i]-j*r[i+2]for i in (5,6)]for r in D]
 small=[r[:5]+[r[11]]for r in D]
 for mode,V in enumerate([large,small]):
  G,g=elim(V,t*(t+1)*(s+1)*(t-s))
  if mode==0:assert g==1
  else:
   p=t**3+12*t*t+9*t+9
   assert g==t**3*(t+7)*(t+8)*p and all(p(i,0)for i in range(13))
   assert gcd([f.subs({'t':6})for f in G])==s+7 and gcd([f.subs({'t':5})for f in G])==s+9
   assert G[4]%p==2*(t*t*s+5*t*t+t+6*s+8) and not (G[4].compose(t,7*t*t+6*t+3))%p
  L=[[f.subs({'t':0})for f in u]for u in V]
  if mode==0:assert gcd(list(minors(L)))==s**6
  else:assert not any(L[4]) and gcd(list(minors(L[:4])))==s**9
 r,k=recover(t,s)
 for root,u in [(t-5,4*I),(p,7*t*t+6*t+3)]:
  def ev(q):return q.compose(t,u)%root
  common=[ev(q) for q in cofs([list(r)for r in zip(*D)][:4])]
  assert common[3] and common[4] and ev(r)
  cols=[z[:4]+[e*r*(r*z[13]-k*z[12])-(2*k-B6*r)*(k*z[7]-r*z[8])]for z in D]
  assert ev(det(cols))
 print('double split incl t=0 and rank defects PASS')
def singular():
 s,u,t,h=setup('s','u','t','h')
 N=NL(t,s);P=mul(dif(mon(26),mon(13,2*u)),N)
 F,j,e,q,L,*_=checkbase(P)
 assert not F[2]
 P0=[v.subs({'t':0}) for v in P]
 f,_,_,_=tangent(P0)
 d=[power([s,O,I],2),mul(X,Y),X,[I]]
 dv=[mul(dif(mon(26),mon(13,2*u)),k)for k in d]
 M=[f(k)for k in dv]
 assert [v[0]for v in M]==[O,8*s**3+5*s**2,8*s**2,O]
 assert [v[1]for v in M]==[s*u,(s+1)*s**6,-s**6,O]
 assert [v[14]for v in M]==[O,-(s+1)*u,u,-s**6]
 for k in dv:
  T=checkbase(add(P0,scal(k,h)))
  assert all(not r.derivative(3).subs({'h':0}) for r in [T[0][4],T[0][5]]+T[4][1:])
 v=f(mul(X,power(Y,12)))
 Z=[q.subs({'u':0})for q in (v[3],v[4],v[11])]
 assert Z==[12*I,11*s*s+7*s+12,7*s+12]
 # fixed unit c direction, rather than making denominators
 N=NL(t*s**6,s)
 N=add(N,scal(add(scal(mul(X,Y),6),scal(X,7*(s-1))),u*t))
 P=mul(dif(mon(26),mon(13,2*u)),N)
 F,j,e,q,L,*_=checkbase(P)
 def ct(r):return R.from_dict({(k[0],0,0,0):v for k,v in r.to_dict().items()if k[1:]==(1,2,0)})
 V=list(map(ct,[F[4],F[5],L[1]]))
 assert V==[10*s**14,7*s**16,8*s**15]
 assert det([Z[:1]+Z[2:],V[:1]+V[2:]])==10*s**14
 print('singular t=0 exact reference and u*t^2 PASS')
def dropA():
 c,v,w=setup('c','v','w',Q=True)
 L=[c,O,I]; P=add(power(L,16),scal(power(L,14),v));D=(5*v**4-64*w)*(7*v**4+64*w)
 f,_,_,_=tangent(P,True)
 def K(d,i):
  return 4*w*w*d[i]-4*w*d[i+2]+d[i+4] if i<7 else 4*w*w*d[15]-4*w*d[16]+d[17]
 a,b=[f(power(L,j))for j in [13,11]]
 assert a[14]==5*v**3/16 and b[14]==-3*v*v/8
 assert a[14]*K(b,8)-b[14]*K(a,8)==v**3*D/65536
 H=mul(X,dif(scal(power(L,10),35*v*v),scal(power(L,14),48)))
 r=f(H)
 assert not any(r[:5]) and K(r,5)==7*v*v*D/4096 and K(r,6)==2*c*K(r,5)
 v,w=setup('v','w')
 N=add(power(Y,3),scal(Y,v))
 f,_,_,_=tangent(pd(N))
 A=dirs(N)
 V=[f(y)for y in A[:3]+[mul(X,power(Y,k))for k in [11,9]]+[A[4]]]
 A0=[r[:5]+[K(r,5),K(r,6)] for r in V]
 assert det([r[:5]for r in A0[:5]])
 vals=[det([r[:4]+[r[j]]for r in A0[:4]+A0[5:]])for j in [4,5,6]]
 assert gcd([vals[0],vals[1].resultant(vals[2],1)])==v**7
 assert not v**12%gcd([vals[0]]+[r0 for r0 in [det([r[:4]+[r[i]]for r in V[:4]+V[5:]])for i in (5,6)]])
 for l in [7,8]:
  u=[det([r[:5]+[r[i]]for r in A0]).compose(v,l*v**4)for i in [5,6]]
  assert gcd(u)==v**13
 print('Y^3+VY exact characteristic-0 derivative and mod-13 ranks PASS')
def dropC():
 s,=setup('s')
 u=s+1
 N=NL(-I,s)
 f,_,_,_=tangent(pd(N))
 assert f(mul([2*I],X,power(Y,14),[s,O,I]))[0]==11*u**4
 assert f(mul(X,power(Y,13)))[1]==f(power(Y,13))[14]==-u**6
 assert f(mon(13))[2]==-1
 V=dirs(N)
 M=[f(y)for y in [V[1],V[2],mul(X,power(Y,6)),mul(X,power(Y,5)),V[4]]]
 def columns(indices,fns):
  return [[r[k]for k in [1,2,3,4]]+[fn(r) for fn in fns]for i,r in enumerate(M)if i in indices]
 for indices in [[0,1,2],[0,1,4]]:assert gcd(list(minors(columns(indices,[]))))==u**6
 for fn in [[lambda r:r[11]],[lambda r:r[7],lambda r:r[8]],[lambda r:r[8]+(7*s+9)*r[7]]]:
  assert gcd(list(minors(columns([0,1,2,4],fn))))==u**6
 for j in [4,11]:
  funcs=[lambda r:-u*u*r[11]+2*j*r[7],lambda r:u*u*(7*s+9)*r[11]+2*j*r[8]]
  assert gcd(list(minors(columns(range(5),funcs))))==u**6
 s,a=setup('s','a')
 u=s+1
 P=add(pd(NL(-I,s)),scal(power(Y,6),a))
 _,j,e,q,L,*_=checkbase(P)
 assert L[4]==-a and L[2]==(7*s+9)*a and j[0]==10*u**5 and e[0]==6*u**3*a and q[0]==5*u*a*a
 from fractions import Fraction
 z=[Fraction(1)]
 for i in range(1,8):z.append(z[-1]*Fraction(2*i-15,2*i))
 for i,k in enumerate(range(8,15)):
  c=(-1)**k*comb(13,k)-sum(z[j]*z[k-j]for j in range(k-7,8))
  assert c.numerator*pow(c.denominator,-1,169)%169==[104,130,117,91,13,168,0][i]
 print('endpoint simple root plus square PASS')
def dropD():
 t,=setup('t')
 u=t+1; N=NL(t,-I)
 f,(j,e,q),B6,F=tangent(pd(N))
 R0,R1=recover(t,-I)
 assert B6==10*t+6 and 2*R1==B6*R0
 assert R0==10*u**16 and R1==11*(t-2)*u**16
 V=dirs(N)
 D=[f(a)for a in V[:4]+[mul(X,power(Y,11)),mul(X,power(Y,10)),V[-1]]]
 A=[r[:5]+[e*r[i]-j*r[i+2]for i in [5,6]]for r in D]
 B=[r[:5]+[r[11]]for r in D]
 C=[y+[r[13]-B6*r[12]/2]for r,y in zip(D,B)]
 for k,(ids,g) in enumerate([([0,1,2],I),([0,1,2,3],I),([0,1,2,3,6],t),([0,1,2,3,4],I),([0,1,2,3,4,6],t*(t+5)),([0,1,2,3,4,5],t+2)]):
  for i,L in enumerate([A,B,C]):
   if i==1 and k>=4:continue
   h=gcd(list(minors([L[n]for n in ids])))
   assert h and not (u**35*(g*g if i else I))%h
 assert not any(x(0)for x in B[-1]) and det([[x[0,]for x in row[:3]]for row in D[:3]])
 Z=[ [int(f(0))for f in [row[3],row[4],row[11]]]for row in D[3:5]]+[[10,7,5]]
 assert nmod_mat(Z,13).det()
 t,s=setup('t','s')
 N=NL(t,s)
 f,(j,e,q),B6,F=tangent(pd(N))
 V=dirs(N)
 V+=[add(mul(X,power(Y,11)),scal(mul(X,power(Y,10)),(s+1)/4))]
 W0=list(map(f,V))
 r,k=recover(t,s)
 assert r(-5,-1)==12 and k(-5,-1)==9
 F=[det([row[:5]+[extra(row)] for row in W0])for extra in [lambda y:y[11],lambda y:e*r*(r*y[13]-k*y[12])-(2*k-B6*r)*(k*y[7]-r*y[8])]]
 assert det([row[:5]for row in W0[:5]])(-5,-1)
 assert all(not h(-5,-1)for h in F)
 assert nmod_mat([[int(h.derivative(i)(-5,-1))for i in (0,1)]for h in F],13).det()
 print('double endpoint generic rows, t=0 boundary, t=-5 jet PASS')
def second():
 from flint import fmpq_mat
 h,=setup('h',Q=True)
 def rd(x,m):
  c=x[(0,)] if hasattr(x,'to_dict') else x
  return int(c.p)*pow(int(c.q),-1,m)%m
 def ga(a):return a[(0,)]
 for v in [0,1]:
  N=NL(-2+13*v+O,-1+12*13+O)
  R0=add(power(Y,13),scal(mul(power(Y,11),add(scal(Y,25),[24*I])),169*8))
  # Newton-correct K from the exact residual in G_14.
  K=0
  for _ in range(3):
   P=mul(R0,add(N,[I*K]))
   f,x,B6,F=tangent(P,True)
   if rd(F,2197)==0:break
   K=(K-rd(ga(F)/ga(f(R0)[14]),2197))%2197
  assert not rd(F,2197) and K==[1716,702][v]
  S,B=even.analytic(P)[-2:]
  L=last(dif(mul(S,S),P),B)[2]
  J=[mul(X,power(Y,i))for i in (14,13,12,11,10,9,8)]
  H=pad([],26)
  for k in range(13):H[2*k+1]=13*I*comb(12,k)*(-1)**k/(2*k+1)
  J.insert(2,H)
  D=[list(map(ga,f(V)))for V in J]
  E=[list(r) for r in zip(*D)]
  M=fmpq_mat([r[:5]for r in E[:5]])
  assert rd(M.det(),13)
  w=[1,13*8,13*7]
  vals=list(M.solve(fmpq_mat([[-sum(a*b for a,b in zip(r[5:],w))]for r in E[:5]])).entries())
  assert [rd(x,13)for x in vals]==[4,3,11,10,6]
  out=[sum(a*b for a,b in zip(r,vals+w))for r in E]
  ratio=ga(L[2])/ga(L[4])
  H0=2*out[11]-ga(L[4])*out[12]
  H1=ga(x[1])*(out[13]-ratio*out[12])-(2*ratio-ga(B6))*(ratio*out[7]-out[8])
  assert [rd(H0,169),rd(H1,169)]==[[65,39],[78,0]][v]
 # Independently recover the displacement coordinates in F13 from T^3,T^5,T^7
 # sampled via formal expansion of ((y-h)^2-1)^13.
 k=setup('h')[0]
 def Aj(j):
  Z=[O]*(14-j+(j//2))
  for m in range((j+1)//2,j+1):
   r=2*m-j
   for i in range(r//2+1):Z[13-m+i]+=I*(comb(13,m)//13)*comb(m,r)*(-2)**r*comb(r//2,i)
  return Z
 def obs(i):
  v=[2*I,-2*k,O,O]
  # powers of 13 paired with h^2 and the lowest new coefficients of N
  A=Aj(3);B=Aj(5);C=Aj(7)
  if i==10:return (8*A[10]*v[0]-8**2*B[8])
  if i==11:return (8*(A[10]*v[1]+A[11]*v[0])+8**2*(B[8]-B[9]))
  if i==9:return 8**2*(B[8]*v[1]+B[9]*v[0])+8**3*(C[6]-C[7])
  return 8**2*B[8]*v[0]-8**3*C[6]
 assert (obs(11)-6*obs(10)).total_degree()==1 and not (obs(11)-6*obs(10))(12)
 assert obs(9)(12)==8*obs(10)(12)%13 and obs(8)(12)==7*obs(10)(12)%13
 print('double endpoint t=-2 exact rational differential PASS')
if __name__=='__main__':
 finite();double();singular();dropA();dropC();dropD();second()

