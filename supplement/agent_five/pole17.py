"""Pole 17 for (12,14). Small eliminations and local matrices; no point sampling.
All lists describing polynomials in the original variable are in descending order.
"""
from itertools import combinations
from flint import nmod_mpoly_ctx,ctx
from math import comb
ctx.threads=1
def add(A,B,k=32):return [(A[i] if i<len(A) else 0)+(B[i] if i<len(B)else 0) for i in range(min(k+1,max(len(A),len(B))))]
def mul(A,B,k=32):
 C=[A[0]*0]*min(k+1,len(A)+len(B)-1)
 for i,a in enumerate(A):
  if a:
   for j,b in enumerate(B[:k+1-i]):
    if b:C[i+j]+=a*b
 return C
def build(u,z,s2,s3,s4,s5,s6):
 I=u*0+1;O=I*0
 T=mul([comb(12,i)*(z-u)**i for i in range(13)],[comb(14,i)*(-z-u)**i for i in range(15)])
 S=[I,O,s2,s3,s4,s5,s6];p=mul(S,S,6)
 M=[I]
 for i in range(1,7):M.append(p[i]-sum(T[j]*M[i-j]for j in range(1,i+1)))
 P=mul(T,M)
 assert P[:7]==p
 return P
def root(A,d):
 S=[A[0]]
 for i in range(1,d+1):
  S.append((A[i]-sum(S[j]*S[i-j] for j in range(1,i)))/2)
 return S
def high(P):
 assert not P[1]
 S=root(P,16)
 B=root(S,8)
 J=add(mul(B,B),[-p for p in S])
 G=add(mul(S,S),[-p for p in P])
 L=G[20:24];H=G[20:30]
 for i in range(4):
  L[i]=H[i]
  for j in range(min(9,len(H)-i)):H[i+j]-=L[i]*B[j]
 Q=mul(L,L)
 def pi(T):return [T[i]-B[i]*T[0] for i in (2,3,5)]
 return [J[9],*G[17:20],L[1],H[5]],S,[J[i] for i in (10,11,13)],pi(H[4:]),pi(Q)

def factor(u,n):return [comb(n,i)*u**i for i in range(n+1)]
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**i*a*det([b[:i]+b[i+1:]for b in A[1:]])for i,a in enumerate(A[0]))

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def ext(m):
 k=m.degrees()[0];p=fmpz_mod_poly_ctx(17)([int(m[(j,0,0,0)]) for j in range(k+1)])
 assert p.is_irreducible()
 F=fq_default_ctx(modulus=p,var='x')
 u0=F.gen() if k>1 else F(-int(p[0]))/int(p[1])
 E=fq_default_poly_ctx(F)
 def cv(g,*v):
  hs=[E(u0)]+list(map(E,v))+[E(0)]*(3-len(v));vs=[[E(1)] for _ in hs];res=E(0)
  for key,z in g.to_dict().items():
   term=E(int(z))
   for i,j in enumerate(key):
    while len(vs[i])<=j:vs[i].append(vs[i][-1]*hs[i])
    term*=vs[i][j]
   res+=term
  return res
 return E,u0,cv
def gcd(list0):
 g=list0[0]
 for f in list0[1:]:g=g.gcd(f)
 return g

def sqdata(u):
 # q2 = q3 = 0 uniquely fix the cubic on a square.
 I=u*0+1
 T0=mul(factor(I-u,6),factor(-I-u,7))
 D=[I]
 for i in range(1,4):
  D.append(-sum(T0[j]*D[i-j] for j in range(1,i+1)))
 return T0,mul(T0,D)

def finite():
 R=nmod_mpoly_ctx.get(('u','a','b','c'),17)
 u,a,b,c=R.gens();O=u*0
 H,S,*_=high(build(u,O+1,O,O,a,b,c))
 W=[H[1],H[2],a*H[4]-c*H[3],a*H[5]-(S[10]-(b*b+a*c)/2)*H[3]]
 d=H[0].derivative(3)
 r=H[0]-d*c
 assert d==-(u**3+12*u**2+9*u+7) and not r.derivative(3)
 H1=[H[0].resultant(h,3)for h in W]
 H2=[H1[i].resultant(H1[j],2)for i,j in combinations(range(4),2)]
 H3=[r.resultant(W[0].resultant(W[j],3),2) for j in (1,2)]
 assert d.gcd(H3[0].resultant(H3[1],1))==1
 g=gcd([H2[0].resultant(H2[i],1) for i in [1,2,4]])
 K=(u+5)*(u+9)*(u**2+13*u+10)*(u**3+9*u**2+16*u+2)
 assert g==u**18*(u+2)*(u+4)**8*(u**2+10*u+15)*K*d**316
 T0,T=sqdata(u)
 assert high(mul(T,T))[0][0]==7*u*u*K
 for m,_ in g.factor()[1]:
  if not d%m:continue
  E,x,cv=ext(m)
  y=E.gen()
  A=gcd([cv(h,y) for h in H2])
  if m==u:
   assert A==(y+11)*(y+16)*(y*y-y+1)
   for p,_ in A.factor()[1]:
    P=p.coeffs()
    # Coefficients are over the prime field. Lift the modulus to a new field.
    zpoly=sum(int(z)*u**i for i,z in enumerate(P))
    R0,alpha,ev=ext(zpoly)
    B=gcd([ev(h.subs({'u':0}),alpha,R0.gen())for h in H1])
    assert B==R0.gen() and alpha!=0
    C=-ev(r.subs({'u':0}),alpha,0)[0]/ev(d.subs({'u':0}))[0]
    assert C==3*alpha+9
    assert all(ev(h.subs({'u':0}),alpha,0,C)[0]==0 for h in H)
   continue
  if K%m:
   assert A==1
   continue
  z,v,c0=[cv(T[i])[0] for i in (4,5,6)]
  assert z!=0 and A==y-z and gcd([cv(h,z,y)for h in H1])==y-v
  assert c0==-cv(r,z,v)[0]/cv(d)[0]
  assert all(cv(h,z,v,c0)[0]==0 for h in H)
 print("Finite projection, both pivots and all extensions PASS")

def smooth_square():
 u,k=nmod_mpoly_ctx.get(("u","e"),17).gens();O=k*0;I=O+1
 T0,S=sqdata(u);T=mul(T0,T0);P0=mul(S,S)
 def derivative(V):
  F=high(add(P0,[k*q for q in V]))[0]
  return [h.derivative(1).subs({'e':0})for h in F[1:5]]
 M=[derivative([O]*i+T)for i in range(4,7)]+[derivative([O]*15+[I])]
 assert det(M).gcd(high(P0)[0][0])==u**2
 print("Nonzero square centers in the slice PASS")

def endpoint_square():
 a,k=nmod_mpoly_ctx.get(("a","e"),17).gens();O=k*0;I=O+1
 T=mul(factor(I,12),factor(-I,14))
 Q=[I,O,a-I]
 P0=mul(mul(factor(I,2),T),mul(Q,Q))
 def derivative(V):
  F=high(add(P0,[k*q for q in V]))[0]
  return [h.derivative(1).subs({'e':0})for h in F[1:]]
 M=[derivative([O]*i+T)for i in (5,6)]
 M.append(derivative([O]*15+[I]))
 for i in (8,9):
  V=mul(mul(factor(I,14-i),factor(-I,14)),mul(Q,Q))
  M.append(derivative([O]*i+V))
 assert det(M)==8*a**16*(a+12)
 assert det(M).subs({'a':8})==7
 print("Endpoint square: two root tails PASS")

def evmat():
 a,b,k,w=nmod_mpoly_ctx.get(("a","b","e","w"),17).gens();O=k*0;I=O+1
 T=mul(factor(I,12),factor(-I,14))
 Q=[I,O,a-2,O,b-a+1]
 P0=mul(mul(factor(I,2),T),Q)
 h,s,j,v,q=high(P0)
 f0=4*w*w*j[0]-4*w*v[0]+q[0]

 def derivative(V):
  F,S,j,v,q=high(add(P0,[k*z for z in V]))
  F.extend(4*w*w*j[i]-4*w*v[i]+q[i]for i in [1,2])
  return [h.derivative(2).subs({'e':0})for i,h in enumerate(F)if i!=2]
 M=[derivative([O]*3+mul([I,2*I],T)),derivative([O]*5+T),derivative([O]*6+T)]
 M.append(derivative([O]*15+[I]))
 M.append(derivative([O]*7+mul(factor(I,11),factor(-I,14))))

 K=(a*a+11*b)*(a**4+14*a*a*b+5*b*b)
 assert h[2]==15*a*(a*a-4*b)*K
 assert s[2]==9*a+9
 assert (s[6]-3*s[4]-9).subs({'a':-1})==0
 assert j[0].resultant(K,1).gcd(a**20)==a**15
 assert K.resultant(j[0],1)==8*a**15
 D=det([r[:5] for r in M])
 g=K.resultant(D,1)
 for i in [5,6]:
  for skip in range(5):
   D1=det([[r[j]for j in range(5) if j!=skip]+[r[i]] for r in M])
   g=g.gcd(K.resultant(f0.resultant(D1,3),1))
 assert g==a**63
 print("All ordinary even non-squares, full projective test PASS")


def inf(u,a,b,c,d):
 T=[comb(25,i)*(-u)**i for i in range(26)]
 I=u*0+1;O=I*0
 S=[I,O,O,O,a,b,c,d];p=mul(S,S,7)
 M=[I]
 for i in range(1,8):M.append(p[i]-sum(T[j]*M[i-j]for j in range(1,i+1)))
 P=mul(T,M)
 assert P[:8]==p
 return P

def infinity():
 R=nmod_mpoly_ctx.get(('a','b','c','d'),17)
 a,b,c,d=R.gens();O=a*0
 H,S,*_=high(inf(O+1,a,b,c,d))
 assert H[0].derivative(3)==6
 W=[H[1],H[2],a*H[4]-c*H[3],a*H[5]-(S[10]-(b*b+a*c)/2)*H[3]]
 G=[H[0].resultant(h,3) for h in W]
 A=[G[0].resultant(G[i],2)for i in (1,2,3)]
 r,s=[A[0].resultant(A[i],1)for i in (1,2)]
 assert r.total_degree()==200 and s.total_degree()==224 and r.gcd(s)==1
 R=nmod_mpoly_ctx.get(('a','b','c','d','r'),17)
 a,b,c,d,r=R.gens();O=a*0
 P=inf(O,a,b,c,d);P[15]+=r
 H=high(P)[0]
 assert H[0]==10*a*b
 assert [f.subs({'b':0})for f in H[1:4]]==[11*a*c*d,5*a**3*c+14*a*d*d-c**3,5*a**3*d+a*r+14*c*c*d]
 assert [f.subs({'a':0})for f in H[1:]]==[14*b*(b*d+c*c),11*c*(b*d+3*c*c),14*d*(b*d+c*c),5*b**3*c+c*r-d**3,b**5-b*b*r+13*b*c*d*d+c**3*d]
 P=inf(O,O,b,O,O);P[15]+=b**3
 F,S,j,e,q=high(P)
 assert not any(F) and j==[5*b*b,O,O] and e==[O]*3 and q==[O,O,15*b**9]
 print("Infinite projection and remaining shapes PASS")

def check_slopes():
 R=nmod_mpoly_ctx.get(('a','b','c','t'),17)
 a,b,c,t=R.gens();O=a*0
 # All centered polynomials with S_2=S_3=0 and S_4=a, S_5=b, S_6=c.
 P=[O+1]+[O]*32
 P[4:7]=[2*a,2*b,2*c]
 F,S,j,e,q=high(P)
 P[15]+=t
 G,V,k,E,Q=high(P)
 assert j==k and [x-y for x,y in zip(G,F)]==[O,O,O,t*a,t*c,t*(S[10]-(b*b+a*c)/2)]
 assert 25*(comb(11,4)-comb(11,3))%17==11

if __name__=="__main__":
 check_slopes();finite();smooth_square();endpoint_square();evmat();infinity()

