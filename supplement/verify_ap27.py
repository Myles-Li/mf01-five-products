"""AP direction in the three asymmetric charts. Weighted elimination at 13."""
if not __debug__:raise RuntimeError("enable assertions")
from verify_even27 import tail,mod,red
from flint import fmpq_mat,nmod_mat,nmod_mpoly_ctx
from frob_square import determinant
def imp(P,n=16):
 o=P[0]*0
 T=o.context()
 def cut(f):
  return T.from_dict({m:q for m,q in f.to_dict().items() if m[0]<=n})
 def mult(Y,Z,j):
  return cut(sum((Y[i]*Z[j-i]for i in range(max(0,j-len(Z)+1),min(len(Y),j+1))),o))
 def root(P,k):
  A=[P[0]]
  for i in range(1,k+1):A.append((P[i]-mult(A,A,i))/2)
  return A
 S=root(P,16);B=root(S,8)
 G=[mult(S,S,j)-P[j]for j in range(30)]
 J=[mult(B,B,j)-S[j]for j in range(14)]
 L=[]
 for j in range(4):L.append(G[20+j]-mult(L,B,j))
 E=[G[j+24]-mult(L,B,j+4)for j in range(6)]
 def pi(V):return [cut(V[i]-V[0]*B[i]) for i in (2,3,5)]
 V=[J[9],G[17],L[1],E[1]]
 J=J[10:12]+[J[13]]
 return [G[18],G[19],*V],list(zip(J,pi(E),pi([mult(L,L,i)for i in range(6)])))
def extract(f,n):
 _,h,c=f.context().gens()
 return sum((int(v)*h**j*c**k for (i,j,k),v in f.to_dict().items()if i==n),0*h)
def apbase(a,z=1,direction=None):
 T,R=tail(a)
 M=nmod_mpoly_ctx.get(('t','h','c'),13)
 t,h,c=M.gens();I=t**0;o=t*0
 def q(i,j):return mod(R[j,i]).compose(h,z*I)

 def P(B,q9):
  if direction is not None:
   return B+[q9 if j==9 else (t**(j-4)*h if j==direction else o)for j in range(7,30)]
  return B+[q9 if j==9 else sum(q(i,j)*t**(j-i)*B[i]for i in [0,2,3,4,5,6]) for j in range(7,30)]
 B=[I,o,o,o,I,o,(c if direction is None else I)*t*t]
 D=fmpq_mat([[3,-4,0,-3],[5,-6,-8,-5],[-15,16,-16,0],[44,-52,48,-29]])
 for i,n in enumerate([8,16,128,512]):
  for j in range(4):D[i,j]/=n
 D=D.inv()
 def ev(q9):
  f,J=imp(P(B,q9),13)
  return [*f[:2]]+[sum(red(D[i,j])*f[j+2]for j in range(4))for i in range(4)],J
 x=o
 f,J=ev(x)
 for j in range(2,14):
  if not j%4:continue
  g=[extract(p,j)for p in f]
  if j%4 in (2,3):B[j%4]-=g[j%4-2]*t**j/11
  else:
   B[5]-=g[2]*t**j
   x-=g[3]*t**j
  f,J=ev(x)
  assert not any(extract(p,j)for p in f[:4])
 if direction is not None:
  return [int(extract(p,i)[0,1,0])for p,i in zip([-x,f[5],f[4]],[5,9,13])]
 v=sum(q(i,9)*t**(9-i)*B[i]for i in [0,2,3,4,5,6])
 return M,B,[v-x,f[5],f[4]],J

def check():
 for a,s in [(10,7),(11,3),(12,-1)]:
  T,B,f,J=apbase(a)
  t,h,c=T.gens()
  Q=[extract(p,i) for p,i in zip(f,[5,9,13])]
  assert [min(m[0]for m in p.monoms())for p in f]==[5,9,13]
  g=Q[0].resultant(Q[1],2).gcd(Q[0].resultant(Q[2],2)).gcd(Q[1].resultant(Q[2],2))
  assert g==(h-s)**(5 if a==12 else 1)
  assert Q[2 if a==12 else 0].subs({'h':s})=={10:12,11:11,12:1}[a]
  T,B,f,J=apbase(a,0)
  t,h,c=T.gens()
  assert [extract(p,i) for p,i in zip(f,[5,9,13])]==[0,0,11*h**13]
  print(a,"resultants",g.factor(),"and Z=0 checked")
 cols={i:apbase(10,direction=i) for i in [7,11,13,15,17]}
 cols[9]=[1,0,0]
 assert [cols[i] for i in range(7,18,2)]==[[1,6,6],[1,0,0],[0,4,8],[0,10,5],[0,0,5],[0,0,1]]
 for j in (11,17):
  assert determinant([cols[i] for i in (7,9,j)])%13
 print("linear terms",cols)

if __name__=='__main__':check()

