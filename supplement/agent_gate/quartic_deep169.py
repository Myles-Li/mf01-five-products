from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
    raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx
from math import comb
T=nmod_mpoly_ctx.get(('z','a','w','k','m'),13)
z,a,w,k,m=T.gens();O=0*z;I=z**0
D=[I,a,I,z**4*w]
def cut(g,n=22):return g%z**n
def prod(A,B,t):
 return sum((A[i]*B[t-i] for i in range(max(0,t-len(B)+1),min(t+1,len(A)))),O)
def eq(P,j):return P[j] if 0<=j<len(P)else O
U=[O]*13
N=[prod(D,D,j) for j in range(7)]
W=[O]*27;H=[O]*26
for i in range(1,13):W[2*i]=k*z**8*(comb(13,i)//13)*(-z*z)**(13-i)
for i in range(13):H[2*i+1]=m*z*(k*z**8*comb(12,i)*pow(2*i+1,-1,13)*(-z*z)**(12-i)if i!=6 else z**12)
def nu(g):return min([t[0]for t in g.to_dict()]+[100])
for loop in range(4):
 # Reconstruct N top-down M D^2 + 2DU shifted down 13, minus W N
 for j in range(6,-1,-1):
    N[j]=cut(prod(D,D,j)+2*prod(D,U,13+j)-prod(W,N,j+26))
 Y=[]
 for j in range(13):
    P=prod(W,N,13+j)+H[13+j]-prod(U,U,13+j)
    Y.append(cut(P/2-prod(D,Y,j)))

 if loop==3:assert Y==U
 U=Y
Fs=[cut(prod(U,U,j)-prod(W,N,j)-H[j],31)for j in range(13)]
assert Fs[11].subs({'a':0})%z**30==O
assert (Fs[11]-z**24*a*k*(9*m**2+10))%z**25==O
assert Fs[9].subs({'a':0})==5*z**30*w*m**2 and not Fs[9]%z**26
assert Fs[8].subs({'a':0,'m':-2})%z**27==5*z**26
print("F11 F9 F8 deep coefficients OK")
from frob_square import *
T=nmod_mpoly_ctx.get(('u','t'),13);u,t=T.gens();o=0*u;I=o+1
F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
A=[o]*8+[I,u,t]
X,L,El=proj(A)
g12=-(X[4]-2*X[3])/(I*(6-18))
g11=-X[3]-9*g12
X,L,El=proj(A+[g11,g12])
assert not any(X)
Q=last(L)
assert j==[o,o,I]
d,e,f=El;r,s,v=Q
D=determinant([j,[d,e,f],Q]);R=4*d*d*v-4*d*r*f+r*r



g=D.subs({'u':4})
for i in range(3):
 def d2(a,b):return a[i]*b[i-1]-a[i-1]*b[i]
 g=g.gcd((d2(j,Q)**2-4*d2(j,El)*d2(El,Q)).subs({'u':4}))
assert g==I
print("gate at y=4 rejected")
