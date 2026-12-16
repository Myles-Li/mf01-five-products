"""Quartic scale, endpoint gap strictly smaller than the four-root scale."""
from verify_inner27 import Local
from flint import nmod_mat
if not __debug__:raise RuntimeError('enable assertions')
from frob_square import nmod_mpoly_ctx,determinant
from math import comb
from itertools import combinations
T=nmod_mpoly_ctx.get(('x','r','t'),13);x,r,t=T.gens();I=x**0;o=0*x
U=x*x+t;D=x+r;N=U*D*D;S=U**7*D
V=-sum(comb(13,i)//13*t**(13-i)*x**(2*i)for i in range(1,13))*N
def col(P):return [sum(((x*0+int(c))*r**j*t**l for (i,j,l),c in (P%S).to_dict().items()if i==k),o) for k in (14,13,12,11,10,9)]
def minors(B):
 g=o
 for idx in combinations(range(len(B[0])),len(B)):
  g=g.gcd(determinant([[f[i]for i in idx]for f in B]))
 return g
def sub(A,u,v):return [[f.compose(x,u,v)for f in row]for row in A]
G=[x**26,x**25,x**13*N,V]
M=[col(p)for p in G]

def ranks():
 assert minors(sub(M,I,t))==t**16*(t+1)**6
 assert determinant([v[:4]for v in sub(M,I,7*I)])==3
 for v in [x**24,x**13]:
  assert minors(sub(M+[col(v)],o,I))==1
 for s in [1,-1]:
  def polar(k):
   return S.compose(x,-s*I,-I)**2//(x-s)**k
  assert minors(sub(M[1:]+[col(polar(k))for k in (9,10)],-s*I,-I))==1
 print("four, five and six row ranks checked")


def fixed_high():
 # Inner (r,t)=(-2,1), with high coefficients of W fixed, no f9.
 s=Local()
 w=s.base(1,-2,1)
 def gf(w):
  W=w+[s.o,s.o]
  C=[sum(W[k]*W[i-k]for k in range(max(0,i-16),min(i,16)+1))for i in range(33)]
  F=[C[i]-sum(C[26+j]*s.Phi[j][i]for j in range(7))for i in range(26)]
  return F[12:]+F[7:12]
 A=[]
 for i in range(14):
  v=w[:];v[i]+=s.z
  A.append([int(f[1])%13 for f in gf(v)[:14]])
 J=nmod_mat(A,13).transpose()
 assert int(J.det())==12
 assert all(int(f[0])%13==0 for f in gf(w))
 b=J.inv()*nmod_mat(14,1,[int(f[0])//13%13 for f in gf(w)[:14]],13)
 for i,c in enumerate(b.entries()):w[i]-=13*int(c)
 assert not any(gf(w)[:14]) and gf(w)[-1]==78
 print("fixed high coefficients: unit derivative and F11/13 = 6")


if __name__=='__main__':
 ranks()
 fixed_high()

