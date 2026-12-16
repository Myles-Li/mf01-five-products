"""Pure motion at m=1. Independent logarithmic derivatives and graded terms.
u^6=13. All checks take place before choosing the ramification.
"""
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,nmod_poly,ctx
from math import comb
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
names=('A','a','b','d','y','w','t','u')
R=fmpq_mpoly_ctx.get(names);F=nmod_mpoly_ctx.get(names,13)
A,a,b,d,y,w,t,u=R.gens()
zero=0*A
def reduce(f):return F.from_dict({i:int(c.p)*pow(int(c.q),-1,13)%13 for i,c in f.to_dict().items() if int(c.p)%13})
def local():
 L=[comb(13,i)*(-A)**i for i in range(14)]
 D=[A**0,13*A,a+91*A*A,b+13*A*a+455*A**3]
 W=[sum(L[i]*D[j]for i in range(14)for j in range(4)if i+j==k)for k in range(17)]
 assert not W[1] and W[2]==a and W[3]==b
 def root(e):
  r=[A**0]
  for k in range(1,17):
   r.append(sum(((i-e*(k-i))*W[i]*r[k-i] for i in range(1,k+1)),zero)/(e*k))
  for p in r:reduce(p)
  return r
 return root(2),root(4)
h,q=local()
def checktable():
 C=a**3-3*b*b
 for f,j,p,v in [(h,9,10*b*C,(5,6,7)),(h,10,8*a*a*C,(11,2,6)),(h,11,a*b*C,(10,9,2)),
                  (h,12,(-6*a**3-3*b**2)*C,(7,12,9)),(q,5,-a*b,(11,1,8)),
                  (q,6,3*a**3+6*b**2,(7,1,1)),(q,7,9*a*a*b,(6,6,1))]:
  assert not reduce(f[j]-p)
  lin=reduce((f[j]-p)/13)
  at=lambda g:g.subs({'A':1,'a':0,'b':0})
  assert [at(g) for g in [lin,lin.derivative('a'),lin.derivative('b')]]==list(v)
  assert all(m[0]+2*m[1]+3*m[2]==j for m in f[j].monoms())
 aa,bb=F.gens()[1:3]
 beta=6*aa**5*bb+4*aa**2*bb**3
 for i in range(9,17):
  f=reduce(h[i]).subs({'A':0})
  a3=aa**3-3*bb*bb
  if i==13:assert f%a3==11*aa*aa*bb**3
  if i>=13:f-=beta*reduce(h[i-13]).subs({'A':0})/2
  assert not f%a3 and all(m[1]>=2 or m[2] for m in (f/a3).monoms())
 print('two logarithmic derivatives, failure at 13, and corrected identity through 16 checked')
def initial(poly,n):
 out=F.constant(0)
 for m,c in poly.to_dict().items():
  j=m[-1]
  if j>n:continue
  need=(n-j+5)//6
  assert not int(c.p)%(13**need)
  if (n-j)%6==0 and (int(c.p)//(13**need))%13:
   out+=F.from_dict({m[:-1]+(0,):int(c.p)//(13**need)*pow(int(c.q),-1,13)%13})
 return out
def opposite(phase):
 B=b*u**2;T=t*u**3;P=a*u**4
 D=-1+(d*T if phase==1 else -T+d*B*T)
 Y=y*T if phase==1 else y*B*T
 def pair(f,i,s=-1):
  f=f[i]
  def at(x1,x2,x3):return f.compose(x1,x2,x3,d,y,w,t,u)
  return at(A**0,P,B)+s*at(D,P-w*T*B,-B*(1+Y))
 _,al,be,dd,yy,ww,tt,_=F.gens()
 def at(z):return z%(be**3-11)
 v=pair(h,10)-T*pair(h,11)
 r=pair(h,9,1)-16*T*h[10].compose(A**0,P,B,d,y,w,t,u)
 eq=7*pair(q,5,1)+8*T*pair(q,6,1)
 assert initial(eq,7)==tt*be**2*(-7*ww+8*12)
 if phase==1:
  assert at(initial(v,9))==tt*(6*dd-20)
  assert at(initial(r,9))==tt*(6*dd+2*yy-16*11)
  assert not (6*(-1)-20)%13 and not (6*(-1)-16*11)%13
  assert (8*12+7*3)%13==0
 else:
  vv=at(initial(v,11)).subs({'w':-3})
  rr=at(initial(r,11)).subs({'w':-3})
  assert vv==tt*be*(6*dd)
  assert rr==tt*be*(6*dd+2*yy)
  assert not at(initial(pair(q,6),9)-10*tt).subs({'y':0})
  assert initial(pair(q,7),6)==12
  assert ((10+12*9)%13,(-20+12*10)%13)==(1,9)
 print('opposite-center step',phase,'passed')
def rest():
 r=nmod_poly([0,1],13)
 assert (r**25-1).gcd(2*(1-r**11)*(1+r)**13+(1+r**11)*(1-r)**13)==r-1
 assert 8*r*6*9-4*r/2+6==r-7
 a0,b0=F.gens()[1:3]
 T0=10*a0+2*b0
 assert 2*(9*(-3*T0/11)+5*T0+7*a0)-a0/2==9*b0
 print('remaining unit, cubic and 25th root obstructions checked')
if __name__=='__main__':
 checktable();opposite(1);opposite(2);rest()
