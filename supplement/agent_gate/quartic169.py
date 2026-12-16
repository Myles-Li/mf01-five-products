"""Non-square inner quartic, independent endpoint coefficient."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from frob_square import *
from itertools import combinations
T=nmod_mpoly_ctx.get(('x','r','t','z'),13);x,r,t,z=T.gens()
U=x*x+t;D=x+r;N=U*D*D;S=U**7*D
def diff(u):return sum(comb(13,i)//13*u**(13-i)*x**(2*i)for i in range(1,13))
V=(diff(z)-diff(t))*N
def col(P):return [sum(((x*0+int(c))*r**j*t**l*z**m for (i,j,l,m),c in (P%S).to_dict().items() if i==k),x*0) for k in (14,13,12,11,10,9)]
P=[x**26,x**13,x**13*N,V,x**25]
M=[col(p)for p in P]
def minors(B):
 return [determinant([[f[i]for i in idx]for f in B])for idx in combinations(range(len(B[0])),len(B))]
def gcd(F):
 g=x*0
 for f in F:g=g.gcd(f)
 return g
def sub(A,W):return [[p.compose(*W) for p in row]for row in A]
I=x*0+1;O=x*0

if not __debug__:raise RuntimeError("enable assertions")
for rr,tt in [(I,t),(O,I)]:
 B=sub(M,(x,rr,tt,O))
 assert gcd(minors(B))==(t**18*(t+1)**6 if rr else I)
 B=sub(M[:4],(x,rr,tt,z))
 L=minors(B)
 d=gcd(L)
 assert d==(t**2*(t+1)**6*(t-z)**8 if rr else (z-1)**8)
 L=[f//d for f in L if f]
 if rr:
    assert gcd([L[0].resultant(f,3)for f in L[1:]])==I
B=sub(M,(x,2*I,2*I,z))
assert determinant([w[:4]for w in B[:4]])==4*(z+3)*(z-2)**8
assert determinant([w[:4]for w in sub(B[:3]+B[4:],(x,r,t,O))])
assert determinant([w[:4]for w in sub(B[:4],(x,r,t,O))])
assert determinant([w[:5]for w in sub(B,(x,r,t,O))])
assert gcd(minors([w[:5]for w in sub(B[:4],(x,r,t,-3*I))]))==I
cols=[M[0],M[1],M[2],col(U**6*D),col(x*U**6*D)]
B=sub(cols,(x,r,-I,-I))
assert gcd(minors(B))==(r*r-1)**7
B=sub(cols,(x,2*I,2*I,2*I))
assert determinant([w[:5]for w in B])
assert gcd(minors(B))==I
print("Ordinary non-square checks passed")
B=sub(M,(x,-I,-I,z))
K=(x-1)**8*(x+1)**7
def col0(P):return [sum(c*z**m for (i,j,l,m),c in (P%K).to_dict().items() if i==k)or O for k in (14,13,12,11,10,9)]
P={i:col0(K**2//(x-1)**i)for i in (9,10,11,13)}
P[8]=col0(K**2//(x+1)**8)
assert determinant([B[1],P[9],P[10],P[11],P[8],B[2]])
assert gcd(minors([B[1],P[9],P[10],B[2],B[3]]))==(z+1)**8
assert gcd(minors([B[1],P[9],P[10],B[2],B[3],B[4]]))==(z*z+7)*(z+1)**8
print("Collision checks passed")
from frob_square import *
T=nmod_mpoly_ctx.get(('u','t'),13);u,t=T.gens();o=0*u;I=o+1
F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
A=[o]*9+[u,I]
X,L,El=proj(A)
g12=-(X[4]-2*X[3])/(I*(6-18))
g11=-X[3]-9*g12
X,L,El=proj(A+[g11,g12])
assert not any(X)
Q=last(L)
assert j==[o,o,I]
d,e,f=[r+s*t for r,s in zip(El,E)];r,s,v=Q
D=determinant([j,[d,e,f],Q]);R=4*d*d*v-4*d*r*f+r*r
assert D==11*u**3+7*u*u*t+8*u*u+7*u*t+3*u+7*t+12
assert R.subs({'u':0})==11*t*t+8*t+3
assert not D(0,2) and R(0,2)
print("Outer W10 check passed")
