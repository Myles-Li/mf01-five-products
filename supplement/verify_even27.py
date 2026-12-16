"""Odd tangent directions with b,c units at the even infinity chart.
h is the *left* endpoint in centered coordinates; z is the full gap.
"""
if not __debug__:raise RuntimeError("enable assertions")
from flint import fmpq,fmpq_mpoly_ctx,nmod_mpoly_ctx
from functools import lru_cache
from even_tail13 import red,val
from math import comb
@lru_cache(None)
def tail(a):
 T=fmpq_mpoly_ctx.get(('h','z'));h,z=T.gens()
 b=27-a
 A=[sum(comb(a-1,k)*comb(b-1,j-k)*(-h)**k*(-h-z)**(j-k)for k in range(j+1)) for j in range(26)]+[h*0]*6
 B=[A[0]]
 for i in range(1,7):B.append(-sum(A[j]*B[i-j]for j in range(1,i+1)))
 R={}
 for i in range(7):
  for j in range(7,32):
   R[j,i]=sum(B[k]*A[j-i-k]for k in range(7-i))*(32-i)/(32-j)
 return T,R
def mod(f,d=1):
 U=nmod_mpoly_ctx.get(('h','z'),13)
 return U.from_dict({m:red(v/d)for m,v in f.to_dict().items() if v})

def check(a):
 T,R=tail(a);H,Z=T.gens()
 def C(j):return mod(R[j,6],13).subs({'z':1})
 def B(j):return mod(R[j,4]).subs({'z':1})
 h,z=B(7).context().gens()
 for j in range(7,30):
  for i in range(7):
   f=R[j,i];assert all(sum(m)==j-i and val(v)>=0 for m,v in f.to_dict().items())
   if i%2:continue
   if i==6:
    assert mod(f)==(-2*(h+z)**13 if j==19 else 0*h)
   if i!=6:
    # In the z/h -> 0 chart only a Frobenius term, or z-degree at least 2.
    g=mod(f)+(2*h**13 if j==i+13 else -h**26 if j==i+26 else 0)
    assert all(m[1]>=2 for m in g.monoms())
   if a==12 and j%2==1 and i<=4:
    assert mod(f).subs({'h':-1,'z':1})==int(j==i+13)
   if a==12 and j%2==0 and j<=18:
    assert val(f(-1,1))>=1
 beta={10:12,11:6,12:2}[a]
 assert all(int(mod(R[j,4]).to_dict()[(j-6,2)])==beta for j in (7,9))
 assert C(7)==-2*(h-(13-a)) and B(7)==beta*(h-{10:7,11:3,12:-1}[a])
 assert [red(R[j,6](1,0)/13)for j in (7,9)]==[11,8]
 assert C(7).gcd(C(9))==1
 if a<12:assert B(7).gcd(B(9))==1
 D=[C(7)*B(j)-B(7)*C(j) for j in (9,11)]
 assert D[0].gcd(D[1])=={10:1+h*0,11:h,12:(h+1)*h**3}[a]
 if a>=11:
  for j in (9,11):
   f=(R[7,4]*R[j,6]-R[j,4]*R[7,6])/13
   degree=(j-9)+(1 if a==11 else 3)
   assert val(f(0,1))==1
   assert mod(f).subs({'z':1})%h**degree==0 and mod(f).subs({'z':1})%h**(degree+1)!=0
   for i in (2,0):
    g=mod(R[7,4]*R[j,i]-R[j,4]*R[7,i]).subs({'z':1})
    assert not g%h**degree
  assert not C(13).subs({'h':0}) and not B(13).subs({'h':0})
 if a==12:
  for j in (9,11,13,15,17):
   for i in (4,2,0):
    assert mod(R[j,i]-R[7,i]*H**(j-7))==( -2*h**13-z**13 if j==i+13 else 0*h )
  assert C(7).subs({'h':-1})==4
  assert C(9)-h*h*C(7)==10*h**3
 print("tail",a,"OK")
from verify_tail182 import odd
from frob_square import determinant,quad_lambda

def ranks():
 R=nmod_mpoly_ctx.get(("r",),13)
 T,L0,J=odd();a,b,c,s=T.gens();r,=R.gens()
 L=dict(L0);L[-1]=[x-c*y for x,y in zip(L[0],L[19])]
 for k in (0,1):
  def sub(f):return f.compose(2+r,1+2*r,r,0*r)if k else f.compose(1+r*0,r,-(1+2*r)/7,0*r)
  j,e,q=map(sub,J)
  for x in (11,0,-1):
   nums=(3,5,7,9,x)
   M=[[sub(f)for f in row]for row in zip(*(L[i]for i in nums))]
   d=determinant(M[:5]);h=g=dd=d
   for z in quad_lambda(M[:5]):
    u=[sum(f*t for f,t in zip(row,z))for row in M[5:]]
    h=h.gcd(u[6])
    g=g.gcd(j*u[1]-e*u[0]).gcd(j*u[4]-e*u[3])
    dd=dd.gcd(determinant([[j,e,q],u[:3],u[3:6]]))
   if k:
    assert j==3*(r-1)**5 and e==r**13 and not q
    for f in (h,g):
     assert f and not (r**20*(r-1)**10)%f
   else:
    assert dd==(r+4)**5
   print("curve",k,"columns",nums,"OK")
 # Specialization with a=1,b=9 belongs to the triple locus.
 assert (-(1+2*9)*pow(7,-1,13)-9**3)%13==0 and (3*9-1)%13==0 and (3*9**2-9)%13==0

if __name__=="__main__":
 for a in (10,11,12):check(a)
 ranks()

