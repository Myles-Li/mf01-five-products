"""Even square at infinity for the three asymmetric pairs."""
from flint import nmod_mat,nmod_poly,fmpq
from verify_tail182 import odd
from verify_even27 import tail,mod,red
if not __debug__:raise RuntimeError("enable assertions")
from verify_even27 import tail,mod
from flint import nmod_mpoly_ctx
def base(a):
 T,R=tail(a)
 C=nmod_mpoly_ctx.get(('h','t'),13);h,t=C.gens();I=h**0;o=0*h
 def sub(j,i):
  return mod(R[j,i]).compose(h,I)
 P=[I,o,t]+[sub(j,4)+t*sub(j,6)for j in range(7,30)]
 W=[I]
 for j in range(1,15):W.append((P[j]-sum(W[k]*W[j-k]for k in range(1,j)))/2)
 def F(d):
  return sum(W[j]*W[28-d-j] for j in range(14-d,15))-P[28-d]
 return h,t,P,W,[F(13),F(11),F(9)-3*P[3]*F(12)],F

def separated(a):
 h,t,P,W,G,F=base(a)
 k=0*h
 for i,u in enumerate(G):
  for v in G[:i]:k=k.gcd(u.resultant(v,1))
 j=4 if a==10 else 5
 m=7 if a==10 else 4
 assert k=={10:(h+6)*(h+9)**13,11:(h+10)*(h+8)**7,12:(h+1)**6*(h+8)**13}[a]
 for r in range(13):
  if k(r,0):continue
  g=0*t
  for f in G:g=g.gcd(f.subs({'h':r}))
  assert g==(t-m if r==j else t if a==12 else 1)
 d=(a+1)//2
 A=(h-j)**d*(h-j-1)**(14-d)
 assert sum((int(c(j,m))*h**(14-i) for i,c in enumerate(W)),0*h)==A
 b=int(P[3](j,m))
 sigma=j+1-a%2
 src=[(h-j-1)**26-1]+[A**2//(h-sigma)**i for i in ([10,13] if a==10 else [7] if a==11 else [9,13])]
 V=[]
 for f in src:
  x=f%A
  V.append([int(x[13,0]),int(x[11,0]),int(x[9,0]-3*b*x[12,0])%13])
 print(a,"separated",V)
 M=nmod_mat(V,13)
 assert M.rank()==(2 if a==12 else len(src))
 if a==12:
  assert V==[[12,0,0],[1,12,7],[2,6,10]]
  assert [int((f%A)[12,0])for f in src]==[0,6,6]
  assert all(not F(i)(12,0)for i in range(7,14))
  for i,r in zip([13,11,9,12],[(0,7),(12,0),(12,0),(1,0)]):
   f=F(i).compose(h-1,t)
   assert (f[1,0],f[0,1])==r


def check():
 T,L,J=odd()
 M=nmod_mat([[int(v(2,1,0,0))for v in L[k][:2]]for k in (3,5,7)],13)
 assert M.tolist()==[[8,1],[8,12],[4,1]]
 assert not any((nmod_mat([[9,10,1]],13)*M).entries())
 x=nmod_poly([0,1],13)
 S=(x*x+1)**7
 for v,d in zip([x**21,x**15+x**13,x**15],[1,9,7]):
  M=nmod_mat([[int((f%S)[j])for j in [13,11,9]]for f in (x**25,x**23,v)],13)
  assert int(M.det())==d
 assert nmod_mat([[int(((x-1)**k)[j])for j in (11,9)]for k in (12,11)],13).det()
 T,R=tail(12)
 P=[fmpq(i==0)for i in range(3)]+[R[j,4](-1,1)for j in range(7,30)]
 S=[P[0]]
 for i in range(1,15):S.append((P[i]-sum(S[j]*S[i-j]for j in range(1,i)))/2)
 def value(j):
  return red((sum(S[i]*S[28-j-i]for i in range(14-j,15))-P[28-j])/13)
 assert [value(j)for j in range(9,14)]==[8,10,2,4,0]
 print("two nested scales and asymmetric nonsquare checked")

if __name__=="__main__":
 check()
 for a in (10,11,12):separated(a)

