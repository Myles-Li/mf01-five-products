"""Mod 13 linearization through the fifth order on the second tangent."""
import os,ctypes
from flint import nmod_poly,ctx
from math import comb
if not __debug__:raise RuntimeError("assertions required")
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
x=nmod_poly([0,1],13)
c=-(1+x)**2
def r(j):
 if j==13:
  return -sum(2*(comb(13,m)//13)*x**m for m in range(1,13,2))
 return -((x+1)**j+(x-1)**j)/j
def L(j):return r(j-4)+c*r(j-6)
v0=(L(9)+c*L(7))//(4*x**3)
assert v0==11*x**2+3*x+6
def calc(v,d):
 def D(j):
  return sum(25*(-1)**k*comb(12,k)*pow(25-2*k,-1,13)*comb(25-2*k,32-j)*(-x)**(j-7-2*k)
             for k in range((j-7)//2+1))
 def U(j):return L(j)+x**2*v*(x-1)**(j-7)+d*D(j)
 a,b,e=c**3*U(7),c*U(11),U(13)
 G=12*a+8*b+7*e
 H=3**5*c**5*U(7)+8*3**3*c**3*U(11)+5*3**2*c**2*U(13)+9*c*U(15)+7*U(17)
 P5=[6*a+5*b+11*e,6*a+6*b+12*e,7*a+12*b+6*e]
 P3=[5*a+b+6*e,8*a+5*b,7*a+2*b+9*e]
 J6=5*(c**3+10*(c*U(8)+U(10)))
 B1=-2*c**4*U(7)+c**2*U(11)+2*c*U(13)+3*U(15)
 B2=-c**2*U(11)-6*c*U(13)+8*U(15)
 def E(vals):
  return vals[0]*c**5+sum(v*c**(5-(j-4)//2)*U(j)for j,v in zip([8,10,12,14],vals[1:]))
 return [U(9)+c*U(7), G,H]+P5+P3+[J6,B1,B2,E([9,7,8,8,7]),E([11,10,4,4,10])]
def test():
 # At r=0 and s=-4x, c=-(1+x)^2 up to quadratic and higher terms
 y=calc(0,10*x**3)
 assert [q.truncate(4)for q in y[:10]]==[v*x**3 for v in (0,7,6,0,3,12,10,8,8,9)]
 print('pure cubic on the centered direction OK')
 for delta in (0,1,4):
  h=calc(v0+delta*x*x,7*delta*x**5)
  assert [q.truncate(5)for q in h[:10]]==[v*x**4 for v in (0,0,0,9,5,1,5,10,2,11)]
  vals=[0,9+delta,5-delta,11+6*delta,8+4*delta,4,2]
  assert [q.truncate(6)for q in h[:3]+h[10:]]==[v*x**5 for v in vals]
  if delta==4:
   assert all((2*m+11*n)%13 for m,n in zip(vals[5:],vals[3:5]))
  print('delta',delta, 'W,cG,-7b,B1,B2,E1,E2',[i%13 for i in vals])
if __name__=='__main__':test()
