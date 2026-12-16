"""Audit the common regular shape by solving the high rows over Z/169."""
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_poly as Poly,nmod_mat as Mat
x=Poly([0,1],169);y=x-1;t=x+1
A=(x*x-1)**13
# tau=13/12 mod 169, so tau*12=13
tau=156
assert tau*12%169==13
def test(r,v,d):
 a,b,c=v
 D=y**2+tau*d;S=x**14*D
 M=x*x*D**2
 extra=sum(tau*w*(A//t**i)for i,w in enumerate(v,1))
 P=A*M+extra
 H=x**13+6  # correct when multiplied by tau
 def high(V):
  out=[]
  for j in range(13,32):
   h=int(V[j])
   assert h%13==0
   out.append((h//13)*12%13)
  return out
 L=[high(2*S*tau*x**i)for i in range(12)]
 L+=[high(-tau*A*x**i)for i in range(6)]
 L+=[high(-tau*H)]
 K=Mat(L,13).transpose();rhs=Mat(19,1,high(P-S**2),13)
 V=K.solve(rhs)
 u=[int(z)for z in V.entries()]
 S+=tau*Poly(u[:12],169)
 M+=tau*Poly(u[12:18],169)
 gamma=tau*u[-1]
 P=A*M+extra+gamma*H
 G=S**2-P
 assert G.degree()<=12
 B=[1]
 for i in range(1,9):B.append(((S[16-i]-sum(B[j]*B[i-j]for j in range(1,i)))*85))
 B=Poly(B[::-1],169)
 J=B*B-S
 q,f=divmod(G,B)
 assert q[3]*2==q[4]*B[7] and not f[7]
 def red(c):
  assert int(c)%13==0
  return int(c)//13*12%13
 # Endpoint rational factor, checked after clearing denominators
 E=(M+gamma*85)*t**r+sum(tau*v[i-1]*t**(r-i)for i in range(1,r+1))
 E=(E(x+1)*((x+2)**r).xgcd(x**4)[1])%x**4
 print("r",r,"d",d,"endpoint Taylor",[red(E[i])for i in range(r+1)],"J",[red(J[i]) for i in [7,6,5]])
 if r==3:
  assert red(J[6]+J[7])*9%13==red(J[5])
  assert [red(E[i])for i in range(3)]==[9,0,1] and u[-1]==3
  assert red(G(x+1)[2])==6
 if r==2:
  assert red(E[1])==6 and not red(E[0])
  assert red(G(x+1)[1])==0
test(3,[5,10,1],12)
# scale the r=2 kernel to first coordinate 12
test(2,[9,8,0],0)
