"""Parallel finite branch; independent s=0, input and endpoint checks."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx as T,nmod_poly as Poly,ctx
from math import comb
ctx.threads=1


from pathlib import Path
from hashlib import sha256
folder=Path(__file__).resolve().parents[1]/'agent_five'/'parunit'
raw=(folder/'final.coeff').read_bytes()
size=12111
assert len(raw)==14*size and max(raw)<13
D,aux,*cs=[Poly(list(raw[j:j+size]),13)for j in range(0,len(raw),size)]
H,C=cs[:6],cs[6:]

assert all(t.degree()<=6389 for t in [D,aux]+cs) and D.degree()==6389
for name,ref in zip(('path.txt','gain.txt','final.coeff'),(
        '1bffeb460bd999f2d95901e9da29667cc78f1cb521facd0ab2f81f03d18c39b9',
        '680194bd06964676e578d114e62ab72981442a4b6eb9496956bbc4bbef6de7a4',
        'e41fd48656b8cea8f2c369eada119633bcd72bb000e620652c1aa83d9ebe9c3d')):
    assert sha256((folder/name).read_bytes()).hexdigest()==ref
print('File hashes and coefficient degrees checked')
s=Poly([0,1],13)
I=s**0
O=0*s
b=s+2
exc=b**16*(b-5)*(b-6)**2*(b-9)**10*(b-10)**12*(b-11)**14
m=D//exc
assert exc*m==D and m.gcd(exc)==1 and m.degree()==6334
print('gcd removed',exc.degree(), 'remaining',m.degree(), 'D(0)',D(0))
J=I
for h in H:
    J=J*h
assert m.gcd(J)==1 and exc.gcd(J**16).degree()==55
g,a,_=J.xgcd(m)
assert g==I
A=[((J//h)*a*t)%m for h,t in zip(H,C)]
assert all(not (h*x-c)%m for h,c,x in zip(H,C,A))
c,d,f,h,v,u=A
def coeff(A,B,j):
    return sum((A[i]*B[j-i]for i in range(max(j-len(B)+1,0),min(j+1,len(A)))),O)%m
def prod(A,B):
    return [coeff(A,B,i)for i in range(min(17,len(A)+len(B)-1))]
V=[I,I,b,c,d,f,h]
W=prod(V,V)[:7]+[v]
P=W+[O]*5+[-u*w%m for w in W]
X=prod(P,P)
Y=prod(X,X)
Z=prod(prod(Y,X),P)
S=Z[:13]+[(Z[k]-Z[k-13])%m for k in range(13,17)]
assert prod(S,S)==P[:17]
gamma=(P[19]-coeff(S,S,19))%m
def frob(p):
    z=[0]*(13*len(p.coeffs()))
    z[::13]=p.coeffs()
    return Poly(z,13)%m
end=O
for w in W:end=(end*u+frob(w))%m
end=(frob(gamma)-end*u.pow_mod(12,m))%m
q=m.gcd(end)
print('endpoint gcd',q.degree(),'gamma remainder',gamma%q)
assert q.degree()==27 and not gamma%q
print('Terminal quotient verified by P^7 and the Frobenius substitution.')
