"""Independent Frobenius and Bezout computation, no discovery-module import."""
from pathlib import Path
import ctypes,os
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
from flint import nmod_poly,ctx
ctx.threads=1
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('assertions required')
def Q(ary):return nmod_poly(list(ary),13)
I=Q([1]);O=Q([]);Y=Q([0,1]);T=Y+6
with (here/'final169.coeff').open('rb')as file:
    u=file.read()
    assert len(u)==12*21910 and max(u)<13
    D0,DD,*vec=[Q(u[i:i+21910])for i in range(0,len(u),21910)]
assert D0.degree()==13602
ex=(T-10)**7*T**22*(T-2)**37
m=D0//ex
assert m*ex==D0 and m.degree()==13536
A=[]
for a,b in zip(vec[:5],vec[5:]):
    assert m.gcd(a)==I
    z=(a.inverse_mod(m)*b)%m if hasattr(a,'inverse_mod') else a.xgcd(m)[1]*b%m
    assert not (z*a-b)%m
    A.append(z)
c,d,e,f,v=A
def mult(a,b,n):
    return [sum((a[j]*b[k-j] for j in range(max(0,k-len(b)+1),min(k,len(a)-1)+1)),O)%m for k in range(n+1)]
P=[I,I,T,c,d,e,f,v]
def power(p,n,k):
    if n==0:return [I]+[O]*k
    return mult(power(p,n-1,k),p,k)
S=power(P,7,16)
for k in range(13,17):S[k]=(S[k]-7*S[k-13])%m
B=power(P,10,8)
assert mult(B,B,8)==S[:9]
G=mult(S,S,29)
assert G[:17]==P+[O]*9
J=mult(B,B,11)
L=mult(G[20:24],power(B,12,3),3)
E=mult(B,L,7)
R=[(G[i+20]-E[i])%m for i in range(4,8)]
W=mult(L,L,3)
def row(i):
    return [ (J[i+8]-S[i+8])%m, (R[i]-R[0]*B[i])%m, (W[i]-W[0]*B[i])%m ]
a,b=row(2),row(3)
from itertools import permutations
A,B=[4*a[0],-4*a[1],a[2],O],[4*b[0],-4*b[1],b[2],O]
N=[A,[O]+A[:3],B,[O]+B[:3]]
res=O
for p in permutations(range(4)):
    term=I
    for i,j in enumerate(p):term=term*N[i][j]%m
    res+=(-1)**sum(i>j for l,i in enumerate(p)for j in p[l+1:])*term
k=m.gcd(res)
print('Frobenius roots, Sylvester determinant gcd',k.degree(),'common with v',m.gcd(v).degree(),flush=True)
r=(Y+5)*(Y**5+5*Y**4+12*Y**3+9*Y**2+4*Y+10)
assert k==r**29 and m.gcd(v)==r
print('gcd(m,Res)=gcd(m,v)^29 with gcd(m,v)=',r)
print('all surviving roots force v=0')
