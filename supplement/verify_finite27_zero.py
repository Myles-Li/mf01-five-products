"""Regular reductions: D=X (X^2 + a X - 1 - a); two more exclusions."""
if not __debug__:raise RuntimeError("enable assertions")
from frob_square import *
def extra(a,b,c,r):
 one=a*0+1;o=0*a
 F,j,E,P,Q,X,Y,last=square_obst(a,b,c)
 D=[one,a,b,c]+[o]*13
 B=[one]
 for i in range(1,9):B.append((D[i]-sum(B[k]*B[i-k]for k in range(1,i)))/2)
 def proj(G):
  L=[]
  for i in range(4):
   L.append(G[12-i]-sum(L[k]*B[i-k]for k in range(i)))
  d=G[7]-sum(L[i]*B[5-i]for i in range(4))
  h=G[8]-sum(L[i]*B[4-i]for i in range(4))
  return [L[1]-B[1]*L[0]/2,d-B[1]*h],L
 P,X=proj([o]*11+[b,-2*a])
 cols=[P,Q]; ls=[X,Y]
 for t in range(1,r+1):
  T,V=proj([one*(-1)**i*comb(t-1+i,i)for i in range(13)])
  cols.append(T);ls.append(V)
 return j,E,cols,ls,last

T=nmod_mpoly_ctx.get(('a',),13)
x,=T.gens();o=0*x
for a0,col,vec in [(-3,[2,4,8],[3,9]),(-8,[9,12,4],[8,8])]:
 a=a0+o;b=-1-a
 j,E,U,L,last=extra(a,b,o,1)
 assert any(parallel(E,j))
 z=[determinant([U[(k+1)%3],U[(k+2)%3]])for k in range(3)]
 G=last([sum(f*g for f,g in zip(z,s))for s in zip(*L)])
 assert z==col and parallel(E,G)==vec
 print(a0,z,parallel(E,G))

