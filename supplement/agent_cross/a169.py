from odd169 import *
from agent_gate.finite169 import base
from flint import fmpq_mpoly_ctx
def a_data():
 (a,t,c,s),H,C0,R=base(extra=True)
 def data(f):
  q=f.compose(a-3,3-2*a+t,c-1+a-t,s);return q.subs({'a':0,'c':0})
 def der(f):
  q=f.compose(a-3,3-2*a+t,c-1+a-t,s)
  return (q.derivative(0)*3+q.derivative(2)*t).subs({'a':0,'c':0})
 rr=[[data(row[i])for i in(0,1,2,4,5)]+[der(row[0])-4*t*der(row[3])]for row in R]
 assert not der(H)
 assert all(not der(f)for f in C0)
 assert all(not (data(row[0])-4*t*data(row[3]))for row in R[:11])
 return t,c,rr

def even(t):
 Z=fmpq_mpoly_ctx.get(('a','b','c'))
 U,V,C=Z.gens();I=U*0+1;o=0*U
 P=[o]*33
 for m,d in enumerate((C,V,U,I),13):
  for i in range(m+1):P[32-2*i]+=comb(m,i)*(-1)**(m-i)*d
 H,L,J,E,Q=forms(P[:32])
 def scalar(f):return f.subs({'a':0,'c':0})
 def der(f):return scalar(H[18].derivative(0)*f.derivative(2)-H[18].derivative(2)*f.derivative(0))
 def red(f):
  return sum((int(n.p)%13*pow(int(n.q),-1,13)*t**e[1]for e,n in f.to_dict().items()),0*t)
 assert not any(scalar(f)for f in [H[18],J[0],E[0],Q[0]])
 vals=[der(f)for f in (J[0],E[0],Q[0])]
 return [red(f/13)for f in vals]
if __name__=='__main__':
 t,w,R=a_data()
 v=even(t);print([f.factor()for f in v])
 D=[det(R[:5]+[[4*w*w*a-4*w*b+c for a,b,c in zip(R[j],R[j+1],R[j+2])]])for j in [5,8]]
 K=4*w*w*v[0]-4*w*v[1]+v[2]
 print('gcd res',gcd_all([x.resultant(y,2)for x,y in combinations([*D,K],2)]).factor())
 print('inf',gcd_all([det(R[:5]+[R[j]])for j in [5,8]]+[v[0]]).factor())

