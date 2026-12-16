"""Lift the two residual cubic triple roots through the last gate."""
if not __debug__:raise RuntimeError("enable assertions")
from verify_finite27_regular import extra
from frob_square import parallel,curves
from flint import nmod_mat
a,b,c=list(curves())[-1]; t=a+2
def system(r,a,b,c):
 j,E,U,L,last=extra(a,b,c,r)
 k=r-2
 U=U[k:];L=L[k:]
 def equations(w):
  G=last([sum(f*g for f,g in zip(w,s))for s in zip(*L)])
  return [sum(f*g for f,g in zip(w,s))for s in zip(*U)]+parallel(E,G)
 return equations

def initial(r):
 eq=system(r,-3+0*t,3+0*t,-1+0*t)
 cols=[]
 for i in range(4):
  cols.append([int(f(0))for f in eq([int(j==i)for j in range(4)])[:2]])
 R,rk=nmod_mat(cols,13).transpose().rref()
 assert rk==2 and [int(R[i,i])for i in range(2)]==[1,1]
 z=[-int(R[i,2])-t*int(R[i,3])for i in range(2)]+[1+0*t,t]
 l,m,f,g=eq(z)
 assert not l and not m and (f[(2,)] or g[(2,)])
 assert f.gcd(g)==(t+1 if r==2 else t-2)
 z=[int(u(12 if r==2 else 2))for u in z]
 assert z==([11,7,1,12]if r==2 else [10,11,1,2])
 print('initial',r,z,f,g)
 return z

def lift(r,h=0):
 if r==2:
  a=-3+0*t;b=3+0*t;c=-1+t
 else:
  a=-3+t;b=3-2*t+2*t**2+h*t**3;c=-1+t-2*t**2-h*t**3-2*t**3
 eq=system(r,a,b,c)
 z=initial(r)
 cols=[]
 for i in [0,1,3]:
  W=z[:];W[i]+=t
  cols.append([int((f-g).derivative(0)(0))for f,g in zip(eq(W),eq(z))])
 for k in range(1,4):
  y=[int(f[(k,)])for f in eq(z)]
  J=nmod_mat(cols+[y],13).transpose()
  R,rk=J.rref()
  print("r,h,k",r,h,k,"column",y,"det",J.det())
  if r==2 or k==3:
   assert rk==4 and (r==2 or int(J.det())==5)
   return
  assert rk==3 and [int(R[i,i])for i in range(3)]==[1,1,1]
  assert [int(R[i,3])for i in range(3)]==([4,9,9] if k==1 else [3,5,1])
  for i,u in enumerate([0,1,3]):z[u]-=int(R[i,3])*t**k
lift(2)
lift(3,0)
lift(3,1)
# derivative row at s=-1
k=7*(1+1+3)
assert (10*k-11*pow(4,-1,13)-1*pow(4,-1,13)-2*3*pow(16,-1,13))%13

