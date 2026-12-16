"""First scale near the infinite triple; regular tails after cancelling q7."""
from verify_even27 import tail,mod,red
from verify_triple13 import x,col,K,P
from frob_square import determinant
if not __debug__:raise RuntimeError("enable assertions")
def check(a):
 T,R=tail(a)
 h,z=mod(R[7,5]).context().gens()
 H=-2*h**13-z**13
 def f(j,i):
  y=mod(R[j,i])
  if j==i+13:y-=H
  if j==i+26:y-=h**26
  if j==19 and i==6:y+=z**13
  return y
 assert f(7,5)=={10:6,11:3,12:1}[a]*z**2
 for j in range(8,30):
  q=f(j,5)//f(7,5)
  assert f(j,5)==q*f(7,5)
  for i in (6,4,3,2,0):
   g=f(j,i)-q*f(7,i)
   assert not g%z**(13 if a==12 else 4)
   assert all(sum(m)==j-i for m in g.monoms())
   if i==6:assert not g
   if i==4 and j==8:assert g=={10:7,11:4,12:0}[a]*z**4
   if i==4 and j==9:assert g=={10:h+5*z,11:8*h,12:0*h}[a]*z**4
   if j==9:assert all(m[1]>=2 for m in f(7,i).monoms())
 print("odd and even tail separation",a)

def columns():
 A=P(1,9)-P(-1,9)
 for p,v in [(K,[3,0,10]),(x**24,[12,4,7]),(A,[5,11,2])]:
  y=col(p)
  assert [int(y[i])for i in (1,5,6)]==v
 assert determinant([[8,1,0],[8,1,1],[8,3,0]])%13
 print("even transverse and projected odd columns checked")

if __name__=="__main__":
 for a in (10,11,12):check(a)
 columns()

