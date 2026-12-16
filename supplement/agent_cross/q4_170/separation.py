"""Check the bad directions of the four nonvertical boundary families."""
from probe import *
from math import comb
def specialized(k,v):
 U=nmod_mpoly_ctx.get(('Z','Y'),13)
 Z,Y=U.gens()
 def series(A,B,j):
  return prod(A,B,j)
 def seventh(row):
  s=[1+0*Z]
  for _ in range(7):s=series(s,row,9)
  return -2*s[9]
 A=(1+(k+1)*Z)/2
 B=(Y+v*Z*Z-A*A+2*Z*A)/2
 f=seventh(series([comb(9,i)*(-Z)**i for i in range(10)],[1+0*Z,A,B],9))
 # Q=(x-z)D^2, D=x^2+Ax+B
 h=Z*B*(Z*Z+A*Z+B)
 # Q=x^3(x+u)^2
 u=(1+k*Z)/2
 line=u*u-v*Z*Z-Y
 # Cubic square at infinity
 A=7+0*Y;B=(Y-A*A)/2
 fc=seventh([1+0*Y,A,B,Z])
 hc=Z*B
 # N=(x^2+Z)(x^2+Ax+B)^2
 B=(Y-A*A-Z)/2
 fn=seventh(series([comb(7,i//2)*Z**(i//2) if not i%2 else 0*Z for i in range(10)],[1+0*Z,A,B],9))
 hn=Z*B*((B-Z)**2+Z*A*A)
 return [(f,h),(line,Z*u*(u+Z)),(fc,hc),(fn,hn)]
def check(k,v,verbose=False):
 rows=specialized(k,v)
 score=[0]*13
 for f,h in rows:
  assert f.leading_coefficient()
  u=f.resultant(h,0)
  v1=f.resultant(f.derivative(0),0)
  val=[int(not u(0,i))+int(not v1(0,i))for i in range(13)]
  if verbose:print('degree',f.degrees()[0],'bad',val)
  for i,x in enumerate(val):score[i]+=x
 for a,b in [(2,8),(10,10)]:
  for i in range(13):
   if (b-v-i*(a-k)**2)%13==0:score[i]+=1
 return score
if __name__=='__main__':
 print('diagnostics',check(1,0,True))


