"""At x^12(x-1)^20, profiles on the right of degree four or five."""
if not __debug__: raise RuntimeError("enable assertions")
from verify_finite27_square import endpoint,kernel6,x,chunk,cf
from flint import nmod_poly
from flint import nmod_mpoly_ctx,nmod_mat
from functools import lru_cache
def roots(n):
 T=nmod_mpoly_ctx.get(tuple("abcde"[:n]),13);a,*_=T.gens();o=a*0;I=o+1
 def rt(W,m):
  s=[I]
  for i in range(1,m+1):s.append(((W[i] if i<len(W)else o)-sum(s[k]*s[i-k]for k in range(1,i)))/2)
  return s
 h=rt([I]+list(T.gens()),15);D=rt(h,10)
 return h,D
@lru_cache(None)
def mons(n,k):
 if n==1:return [(k,)]if k>=0 else []
 return [t+(i,)for i in range(k//n+1)for t in mons(n-1,k-i*n)]
def wt(f):
 return sum(i*j for i,j in enumerate(f.monoms()[0],1))
def check(n,forms,probe):
 k=wt(probe)
 d={m:i for i,m in enumerate(mons(n,k))}
 nr=sum(len(mons(n,k-wt(f)))for f in forms)

 M=nmod_mat(nr+1,len(d),13)
 i=0
 for f in forms:
  items=[(m,int(c)) for m,c in f.to_dict().items()]
  for mo in mons(n,k-wt(f)):
   for t,c in items:M[i,d[tuple(x+y for x,y in zip(mo,t))]]=c
   i+=1
 r=M.rank()
 for t,c in probe.to_dict().items():M[i,d[t]]=int(c)
 r1=M.rank()
 print("degree",n,"weight",k,"matrix",(nr,len(d)),"ranks",r,r1,flush=True)
 assert r==r1
 return (nr,len(d),r)

def main():
 for alpha in (10,11,12):
  ms={10:1,11:0,12:2}[alpha]
  ids,F,j,G,L,E,last=endpoint(alpha,ms,2-ms)
  z,l,eta,q=kernel6(G,L,E,last)
  assert not z[0] and all(z[1:]) and not any(eta)
  print(alpha,ids,z,q)
  if alpha==12:assert z==[0,9,11,10,6,3]
 h,D=roots(4)
 check(4,[D[6]]+h[11:14],h[14]**3)
 h,D=roots(5);a,b,c,d,e=h[1].context().gens()
 f=[D[6]]+h[11:15]
 check(5,f,d*h[15])
 check(5,f,a**19*h[15])
 def spec(t):return t.subs({'a':0,'d':0,'b':1})
 assert spec(D[6])==3*(1+2*c*c)
 assert spec(h[11])%(1+2*c*c)==9*c+3*e
 assert spec(h[13]).compose(a,b,c,d,-3*c)%(1+2*c*c)==7*c
 assert spec(h[13]).compose(a,b,c,d,-3*c).gcd(1+2*c*c)==1
 assert D[6].subs({'a':0,'d':0})==3*(b**3+2*c**2)
 # The derivative and sixth coefficient for square shapes.
 A=[1,2*a,a*a+2*b,2*a*b,b*b,0]
 def sub(f):return f.compose(*[s+0*a for s in A[1:]])
 assert sub(D[6])==7*(a*a+9*b)*(a**4+6*a*a*b+2*b*b)
 M=[[sub(h[i].derivative(k))for k in [2,3]]for i in [11,12]]
 det=M[0][0]*M[1][1]-M[1][0]*M[0][1]
 assert det==10*b**8
 # A pure fifth power in the perturbing polynomial.
 assert [int(h[i](0,0,0,0,1))for i in range(11,16)]==[0,0,0,0,9]
 assert [[int(h[i].derivative(k)(0,0,0,0,1)) for k in range(4)]for i in range(11,15)]==[[int(i==j)for j in range(4)]for i in range(4)]
 Q=nmod_poly([1,5,5,2,0],13)
 assert [int((Q**3)[k])for k in range(5)]==[1,2,12,8,3]
 Y=x-1;B=x**3*Y**5;S=B**2
 R=sum(int((Q*Q)[10-i])*(S//Y**i)for i in range(6,11))
 assert chunk(R%B)[7]==10
 print("quintic profile, unscaled seventh entry 10")

if __name__=="__main__":main()
