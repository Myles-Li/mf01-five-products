"""Odd and even coefficients in the ramified fourfold chart, rho^2=13*u."""
from math import comb
from flint import nmod_mat
if not __debug__:
    raise RuntimeError("enable assertions")
p=13
mod=p**18
half=pow(2,-1,mod)
A=[0]*27
H=[0]*27
for i in range(14):A[2*i]=comb(13,i)*(-1)**(13-i)
for i in range(13):
    H[2*i+1]=pow(2*i+1,-1,mod)*13*comb(12,i)*(-1)**(12-i)%mod if i!=6 else comb(12,6)
def ordinary(L,R,j):
    return sum(L[i]*R[j-i] for i in range(max(0,j+1-len(R)),min(len(L),j+1)))%mod
def calc(args, direct=False):
 u,b,a,c=args
 tau=13*u%mod
 # X^i in L carries rho if i even. X^j in L^2, P or N carries rho if j odd.
 L=[0]*13+[b,a,1,1]
 N=[0]*7
 def sg(j):
    return sum(L[i]*L[j-i]*(tau if not (i%2 or j%2) else 1)
               for i in range(max(0,j-16),min(j+1,17)))%mod
 def pg(j):return (ordinary(A,N,j)+(H[j]*c if j<27 else 0))%mod
 for it in range(40):
    for j in range(32,25,-1):
       N[j-26]=(sg(j)-sum(A[j-i]*N[i] for i in range(j-25,7)))%mod
    # full triangular solve, keeping U^2 from the preceding iterate
    G=[(pg(j)-sg(j))%mod for j in range(13,26)]
    for i in range(13):
       d=G[i]*pow(2*b,-1,mod)%mod
       L[i]=(L[i]+d)%mod
       for k in range(1,min(4,13-i)):
          G[i+k]=(G[i+k]-2*d*L[k+13]*(tau if i%2==0 and k%2 else 1))%mod
 assert all((sg(j)-pg(j))%mod==0 for j in range(13,33))
 S=[L[16]]+[L[16-i]*pow(tau,i//2,mod)%mod for i in range(1,17)]
 K=[1]
 for i in range(1,9):
    K.append((S[i]-ordinary(K,K,i))*half%mod)
 f9=(ordinary(K,K,9)-S[9])%mod
 F=[(sg(i)-pg(i))%mod for i in range(13)]
 e7=(tau*F[7]-K[1]*F[8]-(K[2]-K[1]**2)*F[9])%mod
 out=[f9,F[12],F[10],F[11],e7]
 assert not any(y%p for y in out)
 if direct:return N[:5]+[2,1]
 return [y//p for y in out]
u0=pow(12,-1,13)
# b=2, a+1+c=0, c=-3
args=[u0,2,2,-3]
r=calc(args)
print("base",[v%13 for v in r])
J=nmod_mat([[((x-y)//p)%p for x,y in zip(calc([v+(p if j==i else 0) for j,v in enumerate(args)]),r)][:4]for i in range(4)],p).transpose()
print("Jacobian",J,"det",J.det())
assert not any(v%13 for v in r) and int(J.det())==3
for k in range(1,3):
  assert all(v%p**k==0 for v in r[:4])
  cor=J.inv()*nmod_mat([[(-v//p**k)%p]for v in r[:4]],p)
  args=[a+int(cor[i,0])*p**k for i,a in enumerate(args)]
  r=calc(args)
  print(k,args,[(v//p**k)%p for v in r])

assert args==[350,977,1497,699]
assert all(x%p**3==0 for x in r[:4])
assert r[4]%p**3==12*p**2
m=calc(args,True)
tau=13*args[0]
g=args[3]*tau**3
M=[x*pow(tau,max(0,(5-i)//2),mod)%mod for i,x in enumerate(m)]
P=[sum(M[j]*A[i-j]*pow(tau,(26-i+j)//2,mod) for j in range(max(0,i-26),min(7,i+1)))%mod for i in range(33)]
for i in range(1,26,2):P[i]=(P[i]+g*H[i]*pow(tau,(25-i)//2,mod))%mod
def high(P,n):
 R=[0]*n+[1]
 for j in range(n-1,-1,-1):R[j]=(P[n+j]-ordinary(R,R,n+j))*half%mod
 return R
S=high(P,16);K=high(S,8)
G=[(ordinary(S,S,j)-P[j])%mod for j in range(33)]
assert all(x%mod==0 for x in G[13:])
assert G[10]%13**14==0 and G[11]%13**14==0 and G[12]%13**13==0
assert (ordinary(K,K,7)-S[7])%13**4==0
e=(G[7]-K[7]*G[8]-(K[6]-K[7]**2)*G[9])%mod
assert e%13**15==12*13**3*(tau**11)%13**15
print('direct residual E7 normalized 12')
