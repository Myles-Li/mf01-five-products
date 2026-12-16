"""On the finite sum-27 charts where the pole coefficients all vanish mod 13."""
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
 cols=[P,Q]; ls=[X,Y]
 for t in range(1,r+1):
  T,V=proj([one*(-1)**i*comb(t-1+i,i)for i in range(13)])
  cols.append(T);ls.append(V)
 return j,E,cols,ls,last

a,b,c=list(curves())[-1];t=a+2

def mix(a,b,c):
 j,E,U,L,last=extra(a,b,c,3)
 D=[c,b,a,t*0+1];M=product_poly(D,D)
 K=[sum(M[i-2*s]*((-1)**(13-s)*comb(13,s)//13) for s in range(1,7) if 0<=i-2*s<=6) for i in range(13)]
 k=sum(v*i for i,v in enumerate(K))
 assert k==7*(t*t-t+3)
 for A in (U,L):
  A[1]=[r+4*k*s for r,s in zip(A[1],A[2])]
  A[3]=[r-s for r,s in zip(A[3],A[2])]
  A[4]=[r-4*s for r,s in zip(A[4],A[2])]
 U=U[1:2]+U[3:];L=L[1:2]+L[3:]
 z=[determinant([U[(k+1)%3],U[(k+2)%3]])for k in range(3)]
 G=last([sum(f*g for f,g in zip(z,s))for s in zip(*L)])
 X,Y=parallel(E,G)
 assert X.gcd(Y)==1
 print('r=3 double root OK')
mix(a,b,c)

def cubic():
 for i,(a,b,c) in enumerate(curves()):
  t=a.context().gens()[0]
  j,E,U,L,last=extra(a,b,c,1)
  J,K=parallel(E,j)
  assert J.gcd(K) and not c**40%J.gcd(K)
  z=[determinant([U[(k+1)%3],U[(k+2)%3]]) for k in range(3)]
  G=last([sum(f*g for f,g in zip(z,s))for s in zip(*L)])
  X,Y=parallel(E,G)
  R=X.gcd(Y)
  assert R and R.gcd(3+2*a+b) and not c**80%R.gcd(3+2*a+b)
  assert R.gcd(z[0]) and not (c**8*(t-3 if i==1 else 1))%R.gcd(z[0])
  print('r=1 cubic',i,R.gcd(z[0]).factor(),R.gcd(3+2*a+b).factor())
 j,E,U,L,last=extra(a,b,c,2)
 U=U[1:];L=L[1:]
 z=[determinant([U[(k+1)%3],U[(k+2)%3]]) for k in range(3)]
 G=last([sum(f*g for f,g in zip(z,s))for s in zip(*L)])
 X,Y=parallel(E,G)
 assert X.gcd(Y)==1
 print('r=2 double root OK')
cubic()
def quad():
 T=nmod_mpoly_ctx.get(('a','t'),13);a,t=T.gens();one=0*a+1;o=a*0
 b=-1-a
 F,j,E,S,M,proj,last=quad_obst(a,b,t,one,'direct')
 def W(t):return [o if i%2 or i==0 else comb(13,i//2)//13*t**(13-i//2)for i in range(25)]
 R=product_poly([f-g for f,g in zip(W(-one),W(t))],M)
 A=[o]*26+[one]
 G=[A,[o]+A,[o]*13+[one],[o]*13+M,R,[one*(-1)**(i+1)for i in range(26)]]
 P,L,_=zip(*(proj(f)for f in G))
 # first two R0,R1, gamma, -u13,13,lambda
 V=list(zip(*P))+[(one,one,one/2,o,o,one/2)]
 f=F//a
 assert F==a*f and F.subs({'a':-2})==4*t**4
 p,q=[f.resultant(w,1)for w in parallel(E,j)]
 assert p.gcd(q)==a**24*(a+2)**8
 k=determinant(V)
 d=(a+1)**2+t
 assert F.compose(a,-(a+1)**2)==2*a**5*(a+1)**2*(a**2+a+2)
 def strip(h):
  for u in [t,t+1,d]:
   while h and not h%u:h=h//u
  return h
 K=strip(k)
 assert K.subs({'a':-1}).gcd(f.subs({'a':-1}))==t
 H=t**4+8*t**3+4*t**2+10*t+8
 assert K.subs({'a':0}).gcd(t*(t+3)*H)==t*(t+3)*H and not (t*(t+3)*H)%K.subs({'a':0})
 h=f.resultant(K,1)
 z=[(-1)**l*determinant([r[:l]+r[l+1:]for r in V[1:]])for l in range(6)]
 q=last([sum(v*g for v,g in zip(z,r))for r in zip(*L)])
 for g in parallel(E,q):
  h=h.gcd(f.resultant(strip(g),1))
 assert h==(a+1)**2
 print("quad case incl. resultant",h)
quad()

T=nmod_mpoly_ctx.get(('u',),13)
u,=T.gens()
assert square_obst(u,-1-u,0*u)[0]==10*u*(u+3)*(u+8)*(u+1)**2*(u+2)**2
print("cubic root at zero OK")

