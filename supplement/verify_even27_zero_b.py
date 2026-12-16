"""Uniform differences for the two b=0 positions in the three asymmetric cases."""
from verify_even27 import tail,mod,red,val
from verify_tail182 import odd,six
from frob_square import determinant
from itertools import combinations
if not __debug__:raise RuntimeError("enable assertions")


def regular(a):
 T,R=tail(a)
 h,z=mod(R[7,4]).context().gens()
 cols=[]
 for i in [6,4,2,0]:
  A=[]
  for j in range(7,18,2):
   f=mod(R[j,i],13 if i==6 else 1)
   if j==i+13:f+=2*h**13+z**13
   A.append(f)
  cols.append(A)
 return h,z,cols

def check(a):
 h,z,C=regular(a)
 n=13-a
 for i,x in enumerate(C):
  for k in range(n):
   x=[r-h*h*l for l,r in zip(x,x[1:])]
  if i:assert not any(x)
  else:
   print(a,"C after differences",x)
   assert all(not f%h**(2*n+1+2*j)for j,f in enumerate(x))
   assert x[0]=={10:5,11:5,12:10}[a]*h**(2*n+1)
 def det(ids,rows):return determinant([[C[i][j] for j in rows]for i in ids])
 if a==10:
  D=det([0,1,2],range(3));print("rank3",D.factor())
  assert D==6*(h+z)*(h+2*z)*(h**4+2*h**3*z+3*h**2*z**2+4*h*z**3+6*z**4)*h**3*z**6
  assert det([1,2,3],range(3))==8*h**3*(h+z)**6*z**12
  assert all(not f%(h+z) for f in C[2][:3])
  assert all(not f%(h+z)**3 for f in C[3][:3])
  assert all(not (C[2][j]-(2*h*h+11*h*z)*C[1][j])%z**4 for j in range(3) )
  for i in (0,2):
   assert det([i,1],[0,1]).subs({'h':0,'z':1})!=0
 if a<12:
  g=0*h
  for rows in combinations(range(3),2):g=g.gcd(det([1,2],rows))
  print("rank2",g.factor())
  assert g==[0,z**6*(h+z),h*(h+z)**3*z**6][a-9]
 if a==11:
  assert det([1,2],[0,1])==10*h*(h+z)**3*z**6
 if a>=11:
  assert C[1][0].subs({'h':0,'z':1}) and C[0][0].subs({'h':0,'z':1})
  assert C[2][0].subs({'h':0,'z':1})
  assert all(not C[i][1].subs({'h':0})for i in range(4))

def ranks():
 T,L,J=odd();a,b,c,s=T.gens()
 L[-1]=[x-c*y for x,y in zip(L[0],L[19])]
 for t in (13,0,-1,1,19):
  ids=(3,5,7,9,11,t) if t!=19 else (3,5,7,9,0,19)
  for x in [(1,0,11),(8,0,6)]:
   v,u,delta=six(x,ids)
   j,e,q=(int(f(*x,0))for f in J)
   A,B=(j*u[1]-e*u[0])%13,(j*u[4]-e*u[3])%13
   print(ids,x[0],v,delta,u[6],A,B)
   if x[0]==1:
    assert delta
   else:
    assert (A or B) and j and e and not q
    if t!=1:assert u[6]
    else:
     assert v==[1,0,7,10,1,11] and not u[6]
     # V,W are the two transverse even coefficients at r=6.
     V=10*(6**2+3*6+6)%13
     W=11*(6+8)*(6**2+10*6+10)%13
     B2=2
     f=e*V**2*(V*u[8]-W*u[7])+(V*u[4]-W*u[1])*(2*V*W-B2*V**2)
     assert f%13==10

if __name__=="__main__":
 for a in (10,11,12):check(a)
 ranks()

