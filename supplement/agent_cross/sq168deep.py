"""(12,14) square deep scale at coalescing nonzero normalized endpoints."""
from flint import nmod_poly,nmod_mpoly_ctx,ctx
from math import comb
if not __debug__:raise RuntimeError()
ctx.threads=1
def check():
 t=nmod_poly([0,1],13);I=1+t*0
 def c(j,i):return comb(j,i)if 0<=i<=j else 0
 P=[I]+[c(12,i)-t*(c(12,i-1)-int(i==13))for i in range(1,27)]
 W=[I]
 for i in range(1,14):W.append((P[i]-sum(W[j]*W[i-j]for j in range(1,i)))/2)
 F=[sum(W[j]*W[i-j]for j in range(i-13,14))-P[i]for i in range(14,16)]
 assert F[0]==7*t**14+7*t**13+6*t*t+6*t
 assert F[0].gcd(F[1])==t*(t+1)**2
 print('constant interior scale, common roots 0 and -1')
 R=nmod_mpoly_ctx.get(('A','B','C'),13)
 A,B,C=R.gens()
 rows=[]
 for j in (12,11,10):
  f=lambda n:(-1)**(n-1)*(A*pow(n,-1,13)+B)+C*int(n==1)
  rows.append(sum(f(i)*f(j-i)for i in range(1,j)))
 assert rows==[2*C*B+12*C*A+11*B**2+2*A*B+11*A**2,11*C*B+5*C*A+3*B**2+10*A*B+8*A**2,2*C*B+6*C*A+9*B**2+8*A*B+6*A**2]
 p,q,r=[h.subs({'A':1})for h in rows]
 assert p.resultant(q,'C').gcd(p.resultant(r,'C'))==1
 p,q=[h.subs({'A':0,'B':1})for h in rows[:2]]
 assert p.gcd(q)==1

 from flint import nmod_mat
 assert nmod_mat([[12,2],[5,11]],13).det()
 print('first two or first three layers at -1 independent')
 X=t;Y=X-1
 a,b,c,v=Y**12,Y**11,Y**10,X**11
 assert (X**2*v)%Y**13==1
 assert [[int(f[j])for j in (11,9)]for f in (a,b,c,v)]==[[1,1],[1,3],[0,3],[1,0]]
 for f,w in ((-3*a+b+2*v,9),(3*a-3*b+2*c,4)):
  assert not f[11] and not f[9] and f[12] and f[7]
  assert int(f[10]*f[7]-2*f[12]*f[5])==w
 print('two translated triples violate the terminal condition')
if __name__=='__main__':check()

