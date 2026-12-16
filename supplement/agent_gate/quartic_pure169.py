from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
    raise RuntimeError("enable assertions")
from frob_square import *
T=nmod_mpoly_ctx.get(('a','p','b','c','v'),13);a,p,b,c,v=T.gens()
o=0*a;I=o+1
R=[I,4*a,6*a*a+p,4*a**3+b+2*p*a,a**4+p*a*a+a*b+c,v]
S=[I]
for i in range(1,16):S.append(((R[i] if i<6 else o)-conv(S,S,i))/2)
G=product_poly(S,S)
f,g,i,j,k=G[16],G[18],G[19],G[20],G[21]
h=(i-10*b*f+a*g)//v

q={'a':0,'p':1,'v':0}
u0=b*b+6*c+2
assert (g.subs(q)%u0)==0
assert (f.subs(q)%u0)==8*(c+6)*(c+8)*(c*c+5*c+9)
assert (k.subs(q)%u0)==2*b*(c+4)*(c+7)*(c*c+7*c+4)
assert (f.subs(q)%u0).gcd((6*c+2)*(c+4)*(c+7)*(c*c+7*c+4))==I
assert not (i-10*b*f+a*g).subs({'v':0})
print("boundary equality chi=1/20 checked")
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

def mm(i,j):return M[0][i]*M[2][j]-M[0][j]*M[2][i]
assert mm(0,2)==3*r*t**2*(r**2+t)**6
assert mm(0,4)==O
assert mm(0,5)==4*(r**2+8*t)*t**3*(r*r+t)**6
K=(x-1)**8*(x+1)**7
def c(P):return [int((P%K).to_dict().get((i,0,0,0),0)) for i in (14,12,11,10,9)]
B=[c(x**13*(x-1)**3*(x+1))]+[c(K**2//(x-1)**i)for i in [9,10]]
assert B==[[7,0,5,4,2],[11,1,0,10,0],[6,8,12,8,9]]
assert [(8*a-8*b+c)%13 for a,b,c in zip(*B)]==[0,0,0,12,12]
print("non-square positions checked")
from quartic_local13 import *
T=nmod_mpoly_ctx.get(('r','d','g'),13);r,d,g=T.gens();o=0*r;I=o+1
def cut(f,k):
 return T.from_dict({m:v for m,v in f.to_dict().items()if 3*m[0]+m[1]+5*m[2]<=k})
ids=list(range(11))+[12,13]
def F(S):
 A=[I]+[r**i*S[15-i]for i in range(9)]
 B=[I]
 for i in range(1,9):B.append(cut((A[i]-conv(B,B,i))/2,17))
 Q=cut(conv(B,B,9)-A[9],17)
 assert not Q%(r*r)
 return [Q//(r*r)+g]+[cut(conv(S,S,i),11)for i in range(14,26)]
S=[o]*11+[o,o,I,2*I,I,r]
M=[]
for j in ids:
 A=S[:];A[j]+=d
 M.append([int(f[0,1,0])for f in F(A)])
N=nmod_mat(M,13).inv()
S[11]=d
for k in range(1,12):
 R=F(S)
 for j,i in enumerate(ids):
    S[i]-=sum(f*int(N[t,j])for t,f in enumerate(R))
    S[i]=cut(S[i],k)
assert not any(F(S))

for j,y in enumerate([d*d,11*r*d*d+8*d**5,3*r*r*d*d+r*d**5,9*r**3*d**2+12*r**2*d**5+12*r*d**8+2*d**11+12*d**4*g]):
 assert cut(conv(S,S,9+j),2+3*j)==y
print("three-parameter fourfold series checked")
T=nmod_mpoly_ctx.get(('u',),13);u,=T.gens();I=u**0;O=u*0
_,j,E,S,M,proj,last=quad_obst(I,O,O,I,'direct')
X,_,_=proj([O]*9+[I,11+8*u,3+u,9+12*u+12*u*u+2*u**3])
assert 6*X[3]-9*X[4]==4*u+7
q=11+8*u
assert (4*u+7).gcd(10+7*q*q+8*q**3+2*q**4)==I
assert (u*u+u+1).gcd(10*u**4+7*u*u+8*u+2)==I
print("last projected relations checked")
