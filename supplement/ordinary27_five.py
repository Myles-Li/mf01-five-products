"""Three ordinary charts, five-column test. No root-finding required."""
from verify_ordinary27_module import gate
from verify_ordinary27_zero import data_gen,root,wt
from flint import nmod_mpoly_ctx,nmod_mat,nmod_poly
from random import Random
if not __debug__:raise RuntimeError("enable assertions")
def transform(C,L):
 r,_,s,t=L
 c=C[1]/2
 a=8*c
 p=(C[2]-c*c)/2
 h=C[3]/2-c*p
 d=p-c*c
 m=h-c*p+(a-c)*d
 N=d*h-(c*p*p+C[5]-c*C[4])/2
 A=s-p*r
 U=t-h*r-(a-c)*A
 def change(X):
  x,y,z=X
  return x,y-a*x,z-m*x-d*(y-a*x)
 return A,U,N,change

def rows(r,A,U,N,j,eta,scale=1,swap=False):
 # A=scale*B. The last five-vector is (w,1,u,v,u^2).
 j1,n,m=j
 e,f,h=eta
 if swap:
  A,U=U,A
  j1,n=n,j1
  e,f=f,e
  scale=1
 B=A if isinstance(scale,int) else A//scale
 assert B*scale==A
 return [[j1,-e,A,0,0],[n,-f,U,0,0],[m,-h,N*r,scale*U,0],
         [0,0,B,-r,0],
         [0,r*j1,-2*e,0,2*A],[0,r*n,-2*f,0,2*U],
         [0,r*m-A*n,-2*h,2*scale*f,2*N*r]]

def symbolic():
 T=nmod_mpoly_ctx.get(tuple("abcderst"),13)
 a,b,c,d,e,r,s,t=T.gens()
 C=[a**0,a,b,c,d,e]; L=[r,r*a/2,s,t]
 q=gate(C,L)[0]
 A,U,N,change=transform(C,L)
 assert change(q)==(2*r*A,2*r*U,2*(r*r*N+A*U))
 print("Independent B,L symbols: three identities OK")

def raw(k):
 # Reduce L3 modulo F21 before computing the three new rows.
 T,F,L,J,E,q,P=data_gen(k)
 z,a,b,c,d,e,g=T.gens()
 H=root(P,16);C=root(H,8)
 r=L[0]
 A,U,N,ch=transform(C,L)
 A0=sum((3*i-44)*P[i]*H[22-i]/4 for i in range(7,k+7))
 assert not A0%(z*z)
 U=U+(P[1]-C[1]/2)*(A-A0)
 M=rows(r,A0,U,N,ch(J),ch(E),z*z)
 M=[[x+0*z for x in row] for row in M]
 for row,w in zip(M,(26,27,29,24,30,31,33),strict=True):
  for x,d in zip(row,(16,0,4,4,8),strict=True):
   assert all(sum(i*j for i,j in zip(m,wt))+d==w for m in x.monoms())
 return T,F,M,A-A0,ch(J)[1],ch(E)[1]

def replay(k):
 T,F,M,d,n,f=raw(k)
 seeds=[[(7,5,2,1,6,2)],[(1,10,12,9,7,8)],[(2,8,11,6,0,7),(10,10,4,7,12,0)]][k-1]
 for seed in seeds:
  for z in range(1,13):
   pt=[z]+[x*pow(z,i,13)%13 for i,x in enumerate(seed,1)]
   assert not any(g(*pt) for g in F.values()) and not d(*pt)
   rank=nmod_mat([[int(u(*pt)) for u in rr]for rr in M],13).rank()
   assert rank==5 or (not n(*pt) and not f(*pt))
 print("k",k,"raw terms",sum(len(x)for row in M for x in row),"rank tests",12*len(seeds))

def numeric():
 rnd=Random(270513)
 val=lambda:rnd.randrange(13)
 vec=lambda:[val()for _ in range(3)]
 tests=qtests=positives=falses=miss=0
 for i in range(6500):
  r=0 if i%3==0 else val()
  A,U,N=vec()
  if (not r and not (A*U)%13) or not(A or U):continue
  q=[2*r*A,2*r*U,2*(N*r*r+A*U)]
  j,e=vec(),vec()
  if i%7==0:j[1]=e[1]=0
  if r and i%7==1:j=[A,U,val()];e=[2*A,2*U,val()]
  if not any(j[:2]):continue
  if i%4==1:
   w=rnd.randrange(1,13)
   e=[(a*w+b*pow(4*w,-1,13))%13 for a,b in zip(j,q)]
  def deficient(swap):return nmod_mat(rows(r,A,U,N,j,e,swap=swap),13).rank()<5
  p=[nmod_poly([x,-4*y,4*z],13)for x,y,z in zip(q,e,j)]
  ok=p[0].gcd(p[1]).gcd(p[2]).degree()>0
  a=deficient(False);b=deficient(True)
  assert ok==(a and b)
  assert (ok==a or (not r and not j[1]%13 and not e[1]%13))
  assert (ok==b or (not r and not j[0]%13 and not e[0]%13))
  tests+=1;qtests+=(not r);positives+=ok;falses+=a and not ok;miss+=b and not ok
 print("tests, r=0, common, false positives before swap, after swap alone",
       tests,qtests,positives,falses,miss)
if __name__=="__main__":
 symbolic();numeric()
 for k in (1,2,3):replay(k)

