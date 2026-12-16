"""Balanced endpoint collisions. Check every missing column and the h13-only case."""
from frob_square import *
if not __debug__:raise RuntimeError('enable assertions')
from cross_smooth13 import poly_gcd
T=nmod_mpoly_ctx.get(('a','z','l'),13);a,z,l=T.gens();o=0*a;I=o+1
p=a*a+8*a+1;b=-a-1;t=-I;s=I
F,j,E,S,M,proj,last=quad_obst(a,b,t,I,'direct')
def polar(root,k):
 P=product_poly(S,S)
 for _ in range(k):
  Q=[o]*(len(P)-1)
  for i in range(len(Q)-1,-1,-1):Q[i]=(P[i+1]+(Q[i+1]*root if i+1<len(Q)else o))%p
  P=Q
 return P
P=[[-I]+[o]*25+[I],[o]*13+[I],polar(1,9),polar(1,10),polar(1,11),polar(-1,8),polar(1,13)]
N,L,G=zip(*(proj(q) for q in P))
A=[[f%p for f in row]for row in zip(*N)]
def test(v):
 def dot(V):return [sum(x*y[i]for x,y in zip(v,V))%p for i in range(len(V[0]))]
 q=last(dot(L));e=dot(G)
 B,C=parallel(E,j);D,H=parallel(E,e);U,V=parallel(E,q)
 R=((B*V-C*U)**2-4*(B*H-C*D)*(D*V-H*U))%p
 d=determinant([j,e,q])%p
 return R,d,U%p,V%p
def kernel(missing):
 w=[i for i in range(7) if i!=missing]
 v=[o]*7
 for i,x in enumerate(w):v[x]=(-1)**i*determinant([[row[k] for k in w if k!=x]for row in A])%p
 return v
assert not F%p and p.factor()[1]==[(p,1)]
for k in range(7):
 v=kernel(k)
 assert test(v)[0] and all(not sum(x*y for x,y in zip(row,v))%p for row in A)
 print("missing",k,"resultant",test(v)[0])
assert kernel(4)[5] and kernel(5)[4]
v=[u+z*w for u,w in zip(kernel(4),kernel(5))]
R,d,U,V=test(v)
assert poly_gcd(R,d,p)==6*a+5
print("determinant and projected resultant coprime")
from fractions import Fraction
B=[Fraction(1)]
for i in range(1,14):B.append(B[-1]*Fraction(3-2*i,2*i))
assert all(B[i].numerator%13==0 for i in range(8,13))
assert all(B[i].numerator%169 for i in (8,9,10))
assert (2*B[13].numerator+B[13].denominator)%13==0
assert (B[13].numerator%13)!=0 and (B[12].numerator%13)==0
T2=nmod_mpoly_ctx.get(('b','c','d'),13);b,c,d=T2.gens()
H=[b*0+1]
for k in range(1,11):
 H.append((([b*0,b,c,d][k] if k<=3 else b*0)-sum(H[i]*H[k-i]for i in range(1,k)))/2)
D=b**3*d+3*b*b*c*c+2*b*c*d+c**3+10*d*d
assert H[9]==7*(b**3+2*b*c+7*d)*D
assert H[10]==3*(b*b*c+9*b*d+7*c*c)*D
assert 9*D==b*b*c*c-4*c**3-4*b**3*d-27*d*d+18*b*c*d
assert (b*b*c+9*b*d+7*c*c).compose(b,c,-(b**3+2*b*c)/7)==7*(c-b*b/3)**2
print("cubic discriminant and binomial coefficients checked")
