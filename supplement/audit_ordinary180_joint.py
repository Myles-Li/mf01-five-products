"""Independent recurrence on the four rows of orders 15 through 18 and direct Taylor tests."""
from audit_ordinary180_quintic import root,params,chi,mul,conv,cf,inv
def extend(W):
 h=root(W,18);B=root(h,8)
 def one(r):
  d=params(h,B,r)
  F=chi(h,B,d)
  R=mul(B,d,6)+[0]
  for n in range(8,19):
   m=(6-n)*cf(W,n)-conv(h,F,n)
   m+=sum((7+n-2*i)*cf(W,n-i)*R[i] for i in range(1,n))
   R.append(m*inv(n-7)%13)
  return R
 a,b=one(0),one(1)
 return [[a[i+13],(b[i+13]-a[i+13])%13,(-a[i])%13,(a[i]-b[i])%13]for i in range(2,6)]

from flint import nmod_poly
def triples(W):
 lines=extend(W)
 X=nmod_poly([0,1],13)
 T=[x+y*X for x,y,z,u in lines]; R=[-z-u*X for x,y,z,u in lines]
 return [R[0]*T[i]-T[0]*R[i] for i in range(1,4)]
from agent_gate.verify_cubics import sample,direct,pencil,equations,has_solution
from collections import Counter

from flint import nmod_mat
from itertools import combinations
from audit_ordinary27_quad import product
if not __debug__:raise RuntimeError("enable assertions")
def det3(m):
 (a,b,c),(d,e,f),(g,h,i)=m
 return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%13
def row_constraints(M):
 return [nmod_poly([det3([[M[i][2],M[i][3],M[i][j]]for i in ix])for j in (0,1)],13) for ix in combinations(range(4),3)]
def order_at(P,z):
 from math import comb
 return next(k for k in range(1,len(P)) if sum(a*comb(i,k)*pow(z,i-k,13)for i,a in enumerate(P) if i>=k)%13)

def audit():
 stat=Counter()
 for W,v in sample():
  Y=direct(W,v)
  if not Y or not Y[1] or not Y[2][0] or not any(Y[4][:2]):continue
  gamma,r,j,b,Q=Y
  try:M=extend(W)
  except ValueError:continue
  p=nmod_mat([row[2:] for row in M],13)
  m=nmod_mat(M,13)
  assert p.rank()==2 and m.rank()<=3
  assert all((a+r*c+7*v*(e+r*f))%13==0 for a,c,e,f in M)
  lines=row_constraints(M);fs=triples(W)
  for row in lines+fs:assert not row(r)
  stat[m.rank()]+=1
  if m.rank()==3:
   t=next(x for x in lines if x)
   assert t.degree()==1 and (-int(t[0])*inv(int(t[1])))%13==r
  U,P,B,V,T,L=equations(*pencil(W))
  if not V(r) and not T(r):
   stat["pass cubics"]+=1
   if not (j[0]*b[1]-j[1]*b[0])%13 and L(r):
    stat["fail extra"]+=1
    continue
   raw=[0]*12+product(W[::-1],[-v]+[0]*12+[1])
   raw[13]=(raw[13]-gamma)%13
   stat["pass gate"]+=1
   orders=(order_at(raw,0),order_at(raw,v))
   print("passed gate, endpoint orders from Taylor expansion",W,v,orders)
   assert (W,v,r,orders)==([1,1,2,4,11,7,9,8],7,10,(12,13))
   assert all((4*11**2*x-4*11*y+z)%13==0 for x,y,z in zip(j,b,Q))
 print(stat)
 assert (stat[3],stat[2])==(91,1)
 assert stat["pass gate"]==1
 W=[1,1,12,9,11,0,4,12]
 M=extend(W)
 assert not any(row_constraints(M))
 assert triples(W)==[nmod_poly(x,13)for x in [[7,3],[5,4],[10,8]]]
 print("rank two fixture retained")
def residue_check():
 ctr=Counter()
 for W,v in sample():
  p=direct(W,v)
  if p is None: continue
  gamma,r,j,b,q=p
  g=gamma*pow(v,-1,13)%13
  A=W[::-1]
  def t(k):
   from math import comb
   return sum(comb(i,k)*x*v**(i-k)for i,x in enumerate(A)if i>=k)%13
  x,y=(t(0)-g*v)%13,(t(1)-g)%13
  ctr['valid']+=1
  if not x:ctr['level14']+=1
  if not x and not y:
   print('endpoint',W,v,gamma,r,j,b,q,t(2))
   assert (W,v,gamma,r,t(2))==([1,1,8,8,2,9,9,4],8,10,0,7)
   ctr['level15']+=1
   if not any(j) or not any(q) or has_solution(j,b,q):ctr['left']+=1
 print(ctr)
 assert ctr==Counter(valid=116,level14=9,level15=1)
if __name__=='__main__':
 audit()
 residue_check()
