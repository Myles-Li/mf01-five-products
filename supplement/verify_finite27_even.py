"""All six even possibilities M=(X^2+t)(X^2-1)^2, on the regular chart."""
if not __debug__: raise RuntimeError("enable assertions")
from frob_square import *
T=nmod_mpoly_ctx.get(('a','t'),13);a,t=T.gens();one=0*a+1;o=a*0
a=o;b=-one
F,j,E,S,M,proj,last=quad_obst(a,b,t,one,'direct')
def W(t):return [o if i%2 or i==0 else comb(13,i//2)//13*t**(13-i//2)for i in range(25)]
R=product_poly([f-g for f,g in zip(W(-one),W(t))],M)
A=[o]*26+[one]
G=[A,[o]+A,[o]*13+[one],[o]*13+M,R,[one*(-1)**(i+1)for i in range(26)]]
P,L,_=zip(*(proj(f)for f in G))
# first two R0,R1, gamma, -u13,13,lambda
V=list(zip(*P))+[(one,one,one/2,o,o,one/2)]

H=(t+3)*(t**4+8*t**3+4*t**2+10*t+8)
z=[(-1)**l*determinant([r[:l]+r[l+1:]for r in V[1:]])for l in range(6)]
q=last([sum(v*g for v,g in zip(z,r))for r in zip(*L)])

assert determinant(V)==t**2*(t+1)**21*H
assert all(f.gcd(H)==1 for f in z)
assert q[1]%H==5*t**4+2*t**3+5*t**2+5*t+7 and q[1].gcd(H)==1
print('nonzero t, second coordinate',q[1]%H)
from flint import nmod_mat
M0=nmod_mat([[int(f(0,0))for f in r]for r in V],13)
assert M0.rank()==5 and all(not r[3]for r in M0.tolist())
from flint import nmod_mpoly_ctx
from frob_square import determinant
from itertools import combinations
T=nmod_mpoly_ctx.get(('X','t'),13)
X,t=T.gens();o=0*X;I=1+o
def cf(f,k):
 return sum((int(c)*t**j for (i,j),c in f.to_dict().items() if i==k),o)
Z=X**2+t;D=X**2-1
S=Z**7*D
M=Z*D**2;A=X**26-1
B=X**8
for i in [6,4,2,0]:B+=(cf(S,i+8)-cf(B*B,i+8))/2*X**i
J=B**2-S;G=(1+t**13)*M
def col(p):
 s=p//(2*S)
 b=s//(2*B);c=cf(b,7)/2
 j=2*B*b-s;g=2*S*s-p
 l,e=divmod(g,B)
 out=[cf(g,15),cf(g,13),cf(l,3),cf(e,7),cf(j,7)]
 for i in [5,3]:
  out.append(cf(G,6)*(cf(j,i)-(c*cf(J,4) if i==3 else 0))-cf(J,6)*(cf(e,i)-(c*cf(G,4) if i==3 else 0)))
 return out
src=[A*X,X**13,X**13*M,sum(X**k for k in range(1,26,2)),2*A*Z*D*X]
V=list(zip(*(col(p)for p in src)))
H=(t+3)*(t**4+8*t**3+4*t**2+10*t+8)

w=determinant(V[1:6])
assert w.gcd(H)==1 and w%H==7*t**4+2*t**3+11*t**2+2
assert cf(J,6).gcd(H)==1 and cf(J,6)(0,0)==3
assert V[4][4](0,0)==11
print('odd rows minor',w%H)
from flint import nmod_poly as P,nmod_mat as Mat
from math import comb
X=P([0,1],13);D=X**2-1;Z=X**2;M=Z*D**2;A=X**26-1;S=X**14*D
W=sum(X**(2*i)*((-1)**(13-i)*comb(13,i)//13)for i in range(1,13))
B=X**8
for i in [6,4,2,0]:B+=(S[i+8]-(B*B)[i+8])/2*X**i
def normal(g):
 l,e=divmod(g,B)
 return [int(g[i]) for i in [15,14,13]]+[int(c)for c in [l[3],e[7],l[1],l[4],l[2]]]
def residue(p):return normal(p%S)

cols=[residue(f)[:5]for f in [A,A*X,X**13,6*X**13*D**2,W*M,A//(X+1)]]
H=Mat([g+[h]for g,h in zip(cols,[1,1,7,0,0,7])],13).transpose()
v=Mat(6,1,[11,4,9,5,1,0],13)
assert H.rank()==5 and not (H*v).rank()
assert B==X**8+6*X**6+8*X**4+4*X**2+9
assert (W*M%X**13)[12]==10
print('t=0 second matrix',H)
# From y-a, y-b
s=X;a=1+s;b=-1+s
def wk(k):return ((a**(13-k)*b**13+b**(13-k)*a**13)*(-pow(k,-1,13)))%s**13
def g(k):return (wk(k-2)*a**4-2*a*a*wk(k-4)+wk(k-6))%s**13
def f(k):return (g(k)*b**(k+1))%s**13

assert [f(k)%s**5 for k in [7,9,11]]==[11*s**3+9*s**4,11*s**3+11*s**4,11*s**3]
print('t=0 translated coefficients through degree 4 OK')
