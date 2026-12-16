"""Recompute the two infinity resultants by Sylvester/Bareiss.
Top-rank check uses separate power formulas and dictionary row reduction.
No data files, border-rank code, ordinary27_closed or ordinary27_actions imports.
"""
from flint import nmod_mpoly_ctx,nmod_poly
from math import comb
from functools import lru_cache
if not __debug__:raise RuntimeError("enable assertions")

def mul(X,Y,n):
 return [sum((X[j]*Y[i-j]for j in range(max(i+1-len(Y),0),min(i+1,len(X)))),0*X[0])for i in range(n+1)]
def power(X,r,n):
 Y=[X[0]**0]
 for _ in range(r):Y=mul(X,Y,n)
 return Y
def div(X,Y,n):
 assert Y[0]==1
 t=[]
 for i in range(n+1):
  t.append(X[i]-sum((Y[j]*t[i-j]for j in range(1,min(len(Y),i+1))),0*X[0]))
 return t

def coefficients(f):
 v=[[0]*(f.degrees()[0]+1)for _ in range(f.degrees()[1]+1)]
 for (i,j),x in f.to_dict().items():v[j][i]=int(x)
 return [nmod_poly(d,13)for d in v]
def resultant(f,g):
 # Ascending coefficient vectors. Row and column reversals may change the sign.
 x=coefficients(f);y=coefficients(g)
 n=len(x)-1;m=len(y)-1;N=n+m
 zero=nmod_poly([],13);last=nmod_poly([1],13)
 A=[[zero]*i+x+[zero]*(m-i-1)for i in range(m)]
 A+=[[zero]*i+y+[zero]*(n-i-1)for i in range(n)]
 sign=1
 for i in range(N-1):
  if not A[i][i]:
   r=next(j for j in range(i+1,N)if A[j][i])
   A[r],A[i]=A[i],A[r]
   sign*=-1
  v=A[i][i]
  for j in range(i+1,N):
   for k in range(i+1,N):
    t=A[j][k]*v-A[j][i]*A[i][k]
    q,r=divmod(t,last)
    assert not r
    A[j][k]=q
  last=v
 return sign*A[-1][-1]

def proof():
 u,v=nmod_mpoly_ctx.get(("u","v"),13).gens()
 I=u**0;O=u*0
 W=[I,2*u,u*u+2*v-1,2*u*(v-1),v*v-u*u-2*v,-2*u*v,-v*v]
 H=mul([(-1)**(j//2)*comb(7,j//2)*I if j%2==0 else O for j in range(15)],[I,u,v],16)
 U=div(H,mul(W,W,12),14)
 C=power(W,10,8)
 J=mul(C,C,9)[9]-H[9]
 assert not J%u
 def col(V,h):
  r=mul(U,V,14)
  A=mul([r[j]*pow(7-j,-1,13) if j!=7 else O for j in range(15)],W,14)
  return div(A,C,6)[6],r[7],A[14]+h
 a,b,c=col([O,6*I,2*u],0)
 d,e,f=col([O,O,O,-3*u,-v],-1)
 p=resultant(J//u,a*e-b*d);q=resultant(J//u,a*f-c*d)
 assert (p.degree(),q.degree())==(40,68)
 assert p.gcd(q)==nmod_poly([0]*12+[1],13)
 print("Sylvester determinants 40 and 68. Monic gcd = u^12")

def top(a,c,e,g):
 o=0*a
 W=[a**0,a,o,c,o,e,g]
 S=power(W,7,16)
 for i in range(13,17):S[i]-=S[i-13]*a**13/2
 C=power(W,10,8)
 G=mul(S,S,25)
 J=mul(C,C,9)[9]-S[9]
 # C^{-1} and the long division at order six are evaluated in opposite order from lastgate.py.
 D=div(G[20:26],C,5)
 return [J,G[17],G[18],G[19],G[21]-3*C[1]*G[20]/2,D[5],S[5]*g]
@lru_cache(None)
def powers(w,n):
 if not w:return [()]if not n else []
 return [(i,)+r for i in range(n//w[0],-1,-1)for r in powers(w[1:],n-i*w[0])]
def hilbert(X,W):
 eq=[(k,x.to_dict())for k,x in zip([9,17,18,19,21,25,11],X)]
 values=[]
 for n in range(45):
  piv={}
  for k,terms in reversed(eq):
   for r in powers(W,n-k):
    h={tuple(u+v for u,v in zip(m,r)):int(x)for m,x in terms.items()}
    while h:
     p=max(h)
     t=h[p]
     if p not in piv:
      piv[p]={l:y*pow(t,-1,13)%13 for l,y in h.items()}
      break
     for l,y in piv[p].items():
      s=(h.get(l,0)-t*y)%13
      if s:h[l]=s
      else:h.pop(l,None)
  values.append(len(powers(W,n))-len(piv))
  if len(values)>=6 and not any(values[-6:]):break
 return values
def ranks():
 for keep in (0,1):
  gen=nmod_mpoly_ctx.get(tuple("aceg"if keep else "ceg"),13).gens()
  X=top(*gen)if keep else top(0*gen[0],*gen)
  W=(1,3,5,6)if keep else (3,5,6)
  for k in ((7,6)if keep else (7,)):
   v=hilbert(X[:k],W)
   assert (sum(v),len(v))=={(0,7):(18,27),(1,7):(232,33),(1,6):(407,40)}[keep,k]
   print("direct reduction",sum(v),v)
if __name__=="__main__":proof();ranks()

