"""Lift the exceptional directions from finite168a to relative order g."""
from finite168a import paths,obs,trim,common
from flint import fq_default_ctx,fmpz_mod_poly_ctx
from math import comb
class Jet:
 __slots__='a','b','c'
 def __init__(self,a,b=0,c=0):
  self.a=zero+a;self.b=zero+b;self.c=zero+c
 def __add__(x,y):
  if type(y)!=Jet:return Jet(x.a+y,x.b,x.c)
  return Jet(x.a+y.a,x.b+y.b,x.c+y.c)
 __radd__=__add__
 def __neg__(x):return Jet(-x.a,-x.b,-x.c)
 def __sub__(x,y):return x+-y
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if type(y)!=Jet:return Jet(x.a*y,x.b*y,x.c*y)
  return Jet(x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a)
 __rmul__=__mul__
 def inv(x):
  return Jet(1/x.a,-x.b/(x.a*x.a),(x.b*x.b-x.a*x.c)/(x.a**3))
 def __truediv__(x,y):return x*(y.inv() if type(y)==Jet else one/y)
 def __rtruediv__(x,y):return x.inv()*y
 def __bool__(x):return (x.a!=zero) or (x.b!=zero) or (x.c!=zero)
 def __repr__(x):return str((x.a,x.b,x.c))
def field(f):
 global zero,one,O,I
 F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(13)([int(r)for r in f]),var='x')
 zero=F(0);one=F(1);O=Jet(0);I=Jet(1)
 return F.gen()
def conv(A,B,k):
 return sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(len(A),k+1))),O)
def prod(A,B,n=None):return [conv(A,B,k)for k in range(len(A)+len(B)-1 if n is None else n+1)]
def root(A,n):
 y=[I]
 for i in range(1,n+1):y.append(((A[i]if i<len(A)else O)-conv(y,y,i))/2)
 return y
def jet(y,G):
 c,b,a,alpha,beta=y
 D=[c,b,a,I]
 V=[(-1)**(i+1)*I for i in range(26)]
 W=[I*(pow(i//2,-1,13)if i and not i%2 else 0)for i in range(25)]
 H1=[O if i%2==0 else I*pow(i,-1,13) for i in range(13)]
 T=prod(D,D)
 A0=[1/(2*c)]
 for i in range(1,13):A0.append(-conv(A0,D,i)/c)
 N=[f+2*G*conv(D,A0,13+i)for i,f in enumerate(T)]
 Y=[alpha*conv(W,T,i)+beta*V[i]-conv(A0,A0,i)for i in range(13,26)]
 A=[f+G*conv(Y,A0,i)for i,f in enumerate(A0)]
 S=[G*w for w in A]+D
 B=root(S[::-1],8)
 F=[conv(B,B,9)-S[7]]
 Z=[conv(A,A,i)-alpha*conv(W,N,i)-beta*V[i]-G*alpha*H1[i]for i in range(13)]
 L=[]
 for i in range(4):L.append(Z[12-i]-conv(L,B,i))
 F+=[L[1]-B[1]*L[0]/2,Z[7]-conv(L,B,5)-B[1]*(Z[8]-conv(L,B,4))]
 def pj(X):return [X[2],X[3],X[5]-B[1]*X[4]/2]
 Q=pj([conv(L,L,i)-L[0]*L[0]*B[i]for i in range(6)])
 E=pj([O,O]+N[::-1])
 F+=[E[0]*Q[i]-E[i]*Q[0]for i in (1,2)]
 return F
def rowred(M,n):
 r=0;kept=[]
 for j in range(n):
  pos=next((i for i in range(r,len(M))if M[i][j]!=zero),None)
  if pos is None:continue
  kept.append(j);M[r],M[pos]=M[pos],M[r]
  M[r]=[f/M[r][j]for f in M[r]]
  for i in range(len(M)):
   if i==r or M[i][j]==zero:continue
   M[i]=[u-M[i][j]*v for u,v in zip(M[i],M[r])]
  r+=1
 return kept
def ev(f,x):
 a=zero
 for v in list(f)[::-1]:a=a*x+int(v)
 return a
def test():
 for label,D in list(paths())[:2]:
  q,v=obs(D);h=trim(common(q[1:]),D[0]*common(v))
  for f,n in h.factor()[1]:
   x=field(f)
   c,b,a=[ev(p,x)for p in D[:3]]
   v0,v1,v2=[ev(p,x)for p in v]
   y=[c,b,a,-v1/(4*c**26*v0),-v2/(4*c**26*v0)]
   assert not any(jet([Jet(t)for t in y],O))
   def calc(d,e):
    return jet([Jet(t,h)for t,h in zip(y,d)],Jet(0,0,e))
   M=[list(u)for u in zip(*([f.b for f in calc([int(k==i)for k in range(5)],0)]for i in range(5)))]
   A=[r[:]for r in M];keep=rowred(A,5)
   kernel=[]
   for i in range(5):
    if i not in keep:
     ker=[zero]*5;ker[i]=one
     for k,j in enumerate(keep):ker[j]=-A[k][i]
     z=sum(ker[:3],zero)
     kernel.append((z,ker))
   print(label,f.degree(),len(keep),[a!=zero for a,d in kernel])
   def obs2(d):
    z=sum(d[:3],zero)
    rhs=[f.c for f in calc(d,2*z*z)]
    N=[r+[s]for r,s in zip(M,rhs)]
    rowred(N,5)
    return [r[-1]for r in N[len(keep):]]
   if len(keep)==4:
    assert any(t!=zero for t in obs2(kernel[0][1]))
   else:
    assert len(keep)==3 and label=='l' and x==zero
    d0,d1=[h for _,h in kernel]
    assert [obs2(d0),obs2(d1),obs2([x+y for x,y in zip(d0,d1)])]==[[one*3,one*2],[one*9,one*5],[one*7,one*6]]
    print('kernel',kernel,'quad',obs2(d0),obs2(d1),obs2([x+y for x,y in zip(d0,d1)]))
if __name__=='__main__':test()



