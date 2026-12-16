"""Y = X^2-1 in the balanced inner double-root problem."""
from flint import fmpq,nmod_poly
if not __debug__:
    raise RuntimeError("enable assertions")
p=[fmpq(1)]
for i in range(1,8):p.append(p[-1]*(3-2*i)/(2*i))
c=[sum(a*b for k,a in enumerate(p) for j,b in enumerate(p) if k+j==i)for i in range(8,15)]
def red(u):return int(u.p)*pow(int(u.q),-1,13)%13
print('c mod 13',list(map(red,c)),'c8/13',red(c[0]/13))
assert list(map(red,c))==[0]*5+[1,1]
assert red(c[0]/13)
X=nmod_poly([0,1],13)
Y=X*X-1
q0=Y**6
q1=X*Y**6
v=X**13*Y%(Y**7)
K=X**7+3*X**5+6*X**3+10*X
J=K*K-Y**7
assert J.degree()==6 and J[6]==9
print('rows 12 11 9 13 on q0,q1,v')
for i in (12,11,9,13):print(i,q0[i],q1[i],v[i])
assert q0[12] and q1[11]*v[9]!=q1[9]*v[11]
W=q1*v[11]-v*q1[11]
W-=X**13*W[13]
assert W.degree()==9 and W[8]==0
U,E=divmod(W,K)
assert U.degree()==2 and U[1]==0 and E[6]==E[4]==0
print('W',W,'U',U,'E',E)
