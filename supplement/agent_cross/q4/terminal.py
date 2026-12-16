"""Terminal check using only final.coeff and python-flint.
Frobenius exponents are used rather than the root recurrence in solve.py.
"""
from pathlib import Path
from flint import nmod_poly,ctx
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('keep assertions')
ctx.threads=1
s=nmod_poly([0,1],13);zero=0*s;one=1+zero
data=Path(__file__).with_name('final.coeff').read_bytes()
assert len(data)==12*31160 and max(data)<13
coeff=[nmod_poly(list(data[i:i+31160]),13)for i in range(0,len(data),31160)]
d0=coeff[0];H=coeff[2:7];C=coeff[7:]
assert d0.degree()==19159 and d0.leading_coefficient()==1
E=one
for r,k in [(1,17),(6,2),(7,3),(8,13),(9,33),(11,22),(12,17)]:E*=((s-r)**k)
m=d0//E
assert m*E==d0 and m.gcd(E)==1 and m.degree()==19052
assert all(h.gcd(m)==1 for h in H)
print('coordinate degrees',[h.degree()for h in H],[c.degree()for c in C],flush=True)
print('d0 = m E; degrees',m.degree(),E.degree(),flush=True)
def ratio(h,c):
 k,v,_=h.xgcd(m);assert k==1
 r=(v*c)%m
 assert not (h*r-c)%m
 return r
z,c,d,e,g=[ratio(h,x)for h,x in zip(H,C)]
a=1+2*z;b=1+s+3*pow(z,2,m)
Q=[one,a,b,c,d,e]
def conv(V,U,n):
 return sum((V[i]*U[n-i]for i in range(max(0,n-len(U)+1),min(n+1,len(V)))),zero)%m
def prod(V,U,n):return [conv(V,U,i)for i in range(n+1)]
def power(V,j,n):
 if j==1:return V[:n+1]
 W=power(V,j//2,n)
 W=prod(W,W,n)
 return prod(W,V,n)if j%2 else W
W=prod(Q,power([one,-z],3,3),8)
W[6]=(W[6]+g)%m
z13=pow(z,13,m)
P=W+[zero]*4+[(-z13*f)%m for f in W]+[zero]*11
assert len(P)==33
P[19]=(P[19]-g*z13)%m
S=power(P,7,16)
t=7*pow(P[1],13,m)
for i in range(13,17):S[i]=(S[i]-t*S[i-13])%m
B=power(P,10,8)
G=[(conv(S,S,i)-P[i])%m for i in range(33)]
J=[(conv(B,B,i)-S[i])%m for i in range(17)]
assert not any(G[:17]+J[:9])
L=prod(G[20:24],power(B,12,3),3)
R=[(G[20+i]-conv(B,L,i))%m for i in range(10)]
assert not any(R[:4])
F=[J[9],G[17],G[18],G[19],(L[1]-7*B[1]*L[0])%m,(R[5]-B[1]*R[4])%m]
def projection(V):
 U=[(x-V[0]*B[j])%m for j,x in enumerate(V[:6])]
 return U[2],U[3],(U[5]-7*B[1]*U[4])%m
j=projection(J[8:]);v=projection(R[4:]);q=projection(prod(L,L,6))
D=(j[0]*((v[1]*q[2]-v[2]*q[1])%m)
  +j[1]*((v[2]*q[0]-v[0]*q[2])%m)
  +j[2]*((v[0]*q[1]-v[1]*q[0])%m))%m
h=m
for f in F:h=h.gcd(f)
print('gcd with high rows',h.degree(),'with determinant alone',D.gcd(m).degree(),flush=True)
assert D.gcd(m)==(s*s+7*s+2)**3 and not g%D.gcd(m)
print('gcd(m,det) = (s^2+7s+2)^3 divides g',flush=True)
h=h.gcd(D)
print('gcd with high rows and determinant',h.degree(),flush=True)
qz=zero
for v0 in Q:qz=(qz*z+v0)%m
for name,v0 in zip(['z','g','Q(z)','e'],[z,g,qz,e]):
 while h.gcd(v0).degree()>0:h=h//h.gcd(v0)
 print('after requiring nonzero',name,h.degree(),flush=True)
assert h==one
print('No candidate with s outside the seven recorded F13 elements.')

