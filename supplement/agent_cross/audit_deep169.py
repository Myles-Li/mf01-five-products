"""Non-even infinity branches of C5=169. Exact checks with no shared project imports.
A coefficient q^a with 13-adic order r contributes at effective power a+8r.
"""
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,nmod_mpoly_ctx,nmod_poly,nmod_mat,ctx
from math import comb
import ctypes,os
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError('assertions required')
X=fmpq_poly([0,1])
def red(v):
 h=fmpq(v)
 assert int(h.q)%13
 return int(h.p)*pow(int(h.q),-1,13)%13
def root(p):
 d=p.degree()//2
 w=X**d
 for j in range(d-1,-1,-1):w+=(p-w*w)[d+j]*X**j/2
 return w
def direction():
 # r_i changes Phi by X^i(X^2-1)^13. Degree through i=3 is <=29.
 # Thus solve rows 13..29 by polynomial division by 2Y.
 H=sum(fmpq(13*comb(12,i),2*i+1)*(-1)**(12-i)*X**(2*i+1)for i in range(13))
 B=(X**2-1)**13
 p=B-2*H
 y=root(p)
 assert y.degree()==13
 cols=[(y*y-p)/169]
 for d in (H,B*X,B*X**2,B*X**3):
  q,r=divmod(d,2*y)
  assert r.degree()<13 and q.degree()<=16
  cols.append(-r/13)
 expected=[[5,2,0,10],[4,0,10,0],[8,5,0,6],[7,0,6,0]]
 v=[[red(r[i])for r in cols[:4]]for i in range(12,8,-1)]
 assert v==expected and nmod_mat(v,13).det()
 assert red(cols[4][11])==6
 assert all(red(cols[0][i])>=0 for i in range(3,13))
 print('INFSQUARE and RAM: first-order 4x4 matrix and r3/13 at row 11 = 6 verified')
 # Polynomial of degree <= 2 in T at row 12. Only low terms of the diagonal block matter.
 for t in range(13):
  p=B+t*H;y=root(p)
  assert red((y*y-p)[12]/13)==(2+6*t*t)%13
 for a in (2,-2):
  pp=B*(X+a)**2
  yy=root(pp)
  f=yy*yy-pp
  u=sum((-a)**(12-i)*X**i for i in range(13))
  d0=u*u/4
  assert red(4*d0[11])==a%13 and red(f[11]/13)
  ff=(f*d0[11]-f[11]*d0)/13
  assert red(ff[10])==(6 if a==2 else 7)
  k=root(yy)
  assert red((k*k-yy)[6]/13)==12
 print('INNER: two signs of double roots verified over Q')
def quartic_deep():
 # Work with exact rational coefficients through effective degree 30.
 T=fmpq_mpoly_ctx.get(('q','a','w','m'))
 q,a,w,m=T.gens();O=0*q;I=q**0
 def ord13(v):
  n=int(v.p);assert n and int(v.q)%13
  j=0
  while not n%13:n//=13;j+=1
  return j
 def cut(f,n=30):
  return T.from_dict({e:v for e,v in f.to_dict().items() if e[0]<=n and e[0]+8*ord13(v)<=n})
 R=nmod_mpoly_ctx.get(('q','a','w','m','k'),13)
 z,c,r,u,k=R.gens()
 def at(f,l):
  return R.from_dict({(e[0]+8*n,*e[1:],n):red(v/13**n) for e,v in f.to_dict().items()
                       if (n:=ord13(v))*8+e[0]==l})
 def multiply(P,Q):
  g=[O]*(len(P)+len(Q)-1)
  for i,v in enumerate(P):
   if v:
    for j,b in enumerate(Q):
     if b:g[i+j]+=v*b
  return list(map(cut,g))
 # Start from Y=X^13 D. Solve all 20 rows of Y^2-P simultaneously by correcting U,N.
 D=[I,a,I,q**4*w]
 Z=[O]*27;H=[O]*33
 for i in range(14):
  Z[2*i]=cut(comb(13,i)*(-q**2)**(13-i))
  if i<13:H[2*i+1]=cut(13*comb(12,i)*(-q**2)**(12-i)*m*q/(2*i+1))
 assert Z[26]==I
 U=[O]*13
 # X^13+excess coefficient rows are simply long division by Z and by D locally.
 for j in range(6):
  y=U+D
  F=[cut(h-e)for h,e in zip(multiply(y,y),H)]
  N=[O]*7
  for i in range(6,-1,-1):
   N[i]=F[26+i]
   for b,v in enumerate(Z):
    if v:F[b+i]=cut(F[b+i]-N[i]*v)
  assert not any(F[26:])
  if not any(F[13:]):break
  for i in range(13):
   delta=F[13+i]/2
   U[i]-=delta
   for b,v in enumerate(D):
    if i+b<13:F[13+i+b]=cut(F[13+i+b]-2*v*delta)
 else:raise ArithmeticError("no convergence")
 # For 7..12, F is the full residual, including the exact binomial at X^13.
 for i in range(7,13):
  low=[j for j in range(31)if at(F[i],j)]
  print('row',i,'effective powers:',low)
 assert not cut(F[11],23)
 assert at(F[11],24)==z**24*c*k*(9*u*u+10)
 assert not cut(F[11].subs({'a':0}),29)
 assert not cut(F[9],25)
 assert not cut(F[9].subs({'a':0}),29)
 assert at(F[9],30).subs({'a':0})==5*z**30*r*u*u
 assert not cut(F[8],25)
 assert at(F[8],26).subs({'a':0})==z**26*(9*k*u*u+3*k+11*u*u)
 assert not cut(F[7],25)
 assert at(F[8],26).subs({'a':0,'m':-2})==5*z**26
 print('QUARTIC_DEEP: exact residuals through q^30 with 13=q^8 k verified')
if __name__=='__main__':direction();quartic_deep()

