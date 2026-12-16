"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from math import comb
from agent_five.four170_gate import pencil,conv,prod,root,degree,wt
from agent_five.module170 import T,z,a,b,c,d,e,g,nil,one,h,j,eta
from agent_five.cut170 import W,C
_,base,_,delta,n,m,*_=pencil()
cb=C[1]/2
B=W[3]-cb*W[2]
F=[one,-3*z,3*z*z,-z**3]
for _ in range(5):F=prod(F,W,10)
V=prod(C,prod(C,C,7),7)
I=[nil]+[V[i]/(i+1)for i in range(7)]
H=prod(I,F,7)
assert H[4]==delta and m==j[2]-B*j[0] and n==j[1]-W[1]*j[0]

def affine(u):
 U=[nil,nil,nil,u]+[sum((2*(3-i)*h[i]*comb(i-k-1,2)*z**(11+k-i)
          for i in range(k+3,16)),nil)for k in range(4,11)]
 y=[conv(F,U,i)/(7-i) if i!=7 else nil for i in range(11)]
 Y=prod(W,y,10)
 qs=[]
 for i in range(6):qs.append(Y[i]-conv(C,qs,i))
 A,D=qs[3:5]
 assert A==u/4
 r=[Y[i]-conv(C,qs,i)for i in range(11)]
 return conv(H,U,7),r[8]-W[1]*r[7],r[10]-cb*r[9]-B*r[7],2*D-cb*A
p0=affine(nil)
p1=tuple(w-v for w,v in zip(affine(one),p0))
assert affine(2*one)==tuple(v+2*w for v,w in zip(p0,p1))
J,C0,D0,K0=p0
de,C1,D1,K1=p1
assert de==delta
assert [degree(x)for x in p0]==[17,19,21,15]
assert [degree(x)for x in p1]==[3,5,7,1]
assert [de*C0-J*C1,de*D0-J*D1,de*K0-J*K1]==[base[i]for i in (2,3,6)]
assert base[0]==-J/4
# Columns (1, u, tau, v, u v); weights (0,14,8,6,20).
# tau=w/(g z^2), v=(u/4)/(2 tau).
A=[
 [J,de,nil,nil,nil],
 [-C0,-C1,n,nil,nil],
 [-D0,-D1,m,K0/2,K1/2],
 [nil,nil,nil,J,de],
 [nil,-n/4,nil,2*C0,2*C1],
 [-eta[0],nil,g*z*z*j[0],nil,nil]
]
rowwt=[17,19,21,23,25,26]
for row,t in zip(A,rowwt):
 for x,v in zip(row,[0,14,8,6,20]):
  assert not x or (degree(x)+v==t and all(sum(i*j for i,j in zip(k,wt))+v==t for k in x.monoms()))
if __name__=='__main__':
 print('Verified weights',rowwt,'all three recovered coefficients and A=u/4')
 print('Total input terms',sum(len(x)for row in A for x in row))

