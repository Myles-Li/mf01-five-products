"""Independent checks for TRIPLE168 and L4_PATCH 2.5.
Only shared input is the reversed derivative completion in inf168.
Recompute both polynomial roots by binomial series, then long division.
"""
import os,ctypes
from math import comb
from fractions import Fraction
from flint import nmod_poly,nmod_mat,ctx
from inf168 import co,cv,R,val
if not __debug__:raise RuntimeError("assertions required")
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
ctx.threads=1
def endpoint():
 # k=1, h=r indeterminate
 for i in range(7):
  for j in range(8,32):
   d=co(j,i)+(R**13+1)*int(j==i+13)-(1-R**13)*R**(6-i)*int(j==19)-R**13*int(j==26+i)
   assert d.degree()<=j-i and all(int(x.q)%13 for x in d/13)
   if i not in (4,6) or j not in (9,11,13,15,17):continue
   n=(j-9)//2
   if i==6:
    assert cv(d/13)==[10,12,11,9,3][n]
    assert val(d[j-i]/169)==[6,11,8,5,7][n]
   else:assert val(d[j-i]/13)==[1,6,12,10,6][n]
 print("Exact derivative completion D_ji, all 168 terms and the r=0 boundary OK")
def binom(r,j):
 a=Fraction(1)
 for i in range(j):a=a*(Fraction(1,r)-i)/(i+1)
 return a
def conv(a,b,d):
 return sum(a[i]*b[d-i] for i in range(max(0,d+1-len(b)),min(len(a),d+1)))
def expand(p,m,mod):
 # Instead of taking the floor square root twice, truncate the binomial formula.
 def root(n,r):
  h=[0*p[0]]+p[1:n+1]
  assert not h[1]
  w=[p[0]]+h[0:1]*n
  S=w[:]
  for j in range(1,n//2+1):
   a=binom(r,j)
   u=a.numerator*pow(a.denominator,-1,mod)%mod
   w=[conv(h,w,j0).truncate(m)for j0 in range(n+1)]
   S=[x+u*v for x,v in zip(S,w)]
  return S
 S=root(16,2);B=root(8,4)
 G=[(conv(S,S,i)-p[i]).truncate(m)for i in range(30)]
 H=[(conv(B,B,i)-S[i]).truncate(m)for i in range(14)]
 assert not any(G[:17]) and not any(H[:9])
 L=[]
 for i in range(20,24):
  l=G[i];L.append(l)
  for j in range(9):
   if i+j<30:G[i+j]-=(l*B[j]).truncate(m)
 # [F17 F19 F21 F25 L1] F9 F18 L4 L2 (L1-L4n/8)
 return [G[17],G[19],L[1],G[25],L[3],H[9],G[18],L[0],L[2],(L[3]-L[0]*p[3]/8).truncate(m)]
def N(a,b,c,d):
 h=[a**0,-3+0*a,3+a,b-a-1]
 k=[a**0,3+0*a,3+c,c+1-d]
 return [conv(h,k,j)for j in range(7)]+[a*0]*25
def primary(Z,n=1,mod=13):
 f=expand(Z,n+1,mod)
 return [int(y[n])for y in f]
def columns():
 z=nmod_poly([0,1],13)
 x=z;Y=x*x-1
 def f(u):
  P=N(z*0,z*0,z*0,z*0)
  return primary([p+int(u[32-j])*z for j,p in enumerate(P)])[:5]
 m9=f(Y**16//(x-1)**9+Y**16//(x+1)**9)
 m10=f(Y**16//(x-1)**10-Y**16//(x+1)**10)
 v=list(map(f,[x**25,x**23,x**21,x**19,x**13*Y**3,x**13,x**13*(Y**3-1)]))
 X,V,W,U,H,J,T=v
 assert m9==[8,9,12,8,2]
 def det(C):return int(nmod_mat(C,13).det())
 D=[m9,m10,H,J];b=nmod_mat([r[:4]for r in D],13)
 E=[]
 for row in v:
  c=nmod_mat([row[:4]],13)*b.inv()
  E.append(list(map(int,c.entries()))+[(sum(int(k)*p[-1]for k,p in zip(c.entries(),D))-row[-1])%13])
 for idx,target in [([0,1,4,5],6),([0,1,2,6],1),([0,1,2,3],5)]:
  assert det([[E[i][0]-11*E[i][1]]+E[i][2:]for i in idx])==target
  assert det([[E[i][0]-9*E[i][1]]+E[i][2:]for i in idx])
 assert all(sum(i*j for i,j in zip(r,[5,2,2,9,1]))%13==0 for r in [m9,X,V,W,T])
 C=[m9,X,V,H,J]
 assert det(C)==8
 print('L4=0 critical determinants 6,1,5; five-column determinant 8')
 return C
def close():
 def omega(i,k,extra,mod=169):
  z=nmod_poly([0,1],mod)
  P=N(11*z,(1+i)*z,11*z,z)
  if extra:
   H=5*z**3*i
   P[7]+=5*H
   P[9]+=12*H
   P[11]+=11*H
   for j in range(7):P[13+j]+=H*P[j]
   P[13]+=9*k*z*H
   P[19]+=H*(P[6]+3*k*z)
  r=expand(P,5,mod)
  w=sum(x*r[j]for j,x in enumerate([5,2,2,9,0]))+r[9]
  return [*r[:5],w]
 def deriv(k,extra):
  # Degree at most four in i for all z through z^4. Centered interpolation.
  a,b,c,d=[omega(i,k,extra)for i in (1,-1,2,-2)]
  return [(8*u-8*v-w+y)/12 for u,v,w,y in zip(a,b,c,d)]
 for k,extra in [(0,False),(0,True),(1,True),(2,True)]:
  out=deriv(k,extra);F=out[-1]
  if extra:assert all(not int(f[3])%13 for f in out[:-1])
  assert int(F[1])==91 and not int(F[2])%13 and not int(F[3])%13
  assert int(F[4])%13==((7*k+4 if extra else 7)%13)
 assert (-5*pow(11,-1,13))%13==9 and (-10*pow(9,-1,13))%13==9
 assert (9*9)%13==3 and pow(-2*pow(7,-1,13),3,13)==1
 print("close: mixed coefficient 91; mod 13 7*k+4 before the 13*z correction")
def separated(C):
 z=nmod_poly([0,1],169)
 for q in [3,9]:
  a=12*(1+q)
  P=N(a*z,z,a*z,q*z)
  v=expand(P,5,169)
  assert all(not int(w[i])%13 for w in [*v[:4],v[9]]for i in (1,2,3))
  r=[(int(f[1])//13*9+int(f[4]))%13 for f in [*v[:4],v[9]]]
  assert r==({3:[3,0,11,7,4],9:[12,0,5,2,3]}[q])
  y=(-nmod_mat([r],13)*nmod_mat(C,13).inv()).entries()
  assert list(map(int,y))=={3:[0,5,1,8,5],9:[0,7,4,6,7]}[q]
  print('lambda',q,'column',r,'coordinates',list(map(int,y)))
if __name__=='__main__':
 endpoint()
 C=columns()
 close()
 separated(C)


def third():
 # Interpolate deg <= 3 in each variable. Each occurrence supplies z.
 z=nmod_poly([0,1],169)
 for a in range(4):
  for b in range(4):
   for c in range(4):
    P=N(a*z,z,c*z,b*z)
    v=expand(P,4,169)
    assert int((P[5]-3*P[3])[1])%13==(-8*(a-c))%13
    assert not int(v[5][1])%13 and int(v[5][2])%13==6*(a-b*c+1-b*b)%13
    assert not any(int(w[d])%13 for d in (1,2)for i,w in enumerate(v)if i!=5)
    assert [int(w[0]) for w in v[6:9]]==[130,156,91]
    assert [int(w[3])%13 for w in v[:5]]==[9*(1-b**3)*j%13 for j in [8,9,12,8,2]]
    assert [int(w[3])%13 for w in v[6:9]]==[j*(b**3+1)%13 for j in (7,3,3)]
 print('uniform z, z^2, z^3 identities for the separated case OK')
if __name__=='__main__':third()
