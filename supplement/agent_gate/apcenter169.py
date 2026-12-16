"""Direct polynomial perturbation at y^16+y^14, finite centered AP."""
from pathlib import Path
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError("enable assertions")
from flint import fmpq_poly as R,nmod_mat
from math import comb
Y=R([0,1])
def root(p,n):
 z=Y**n
 for i in range(n-1,-1,-1):z+=(p-z*z)[n+i]*Y**i/2
 return z
P=Y**16+Y**14
S=root(P,8);B=root(S,4);G=S*S-P
U=G//B
def jac(j):
    # one perturbation y^j for the even response, or x times it for the odd one
    H=Y**j
    s=H//(2*S)
    b=s//(2*B)
    g=2*S*s-H
    j=2*B*b-s
    u,e=divmod(g-b*U,B)
    q=2*U*u-U[2]**2*b-2*U[2]*u[2]*B
    return [g[7],g[6],u[1],e[3],j[3],j[2],j[1],e[2],e[1],q[3],q[2],q[1]]
def mod(x):return int(x.p)*pow(int(x.q),-1,13)%13
def vec(j):return list(map(mod,jac(j)))
assert S*S-P==G and B.degree()==4 and not B[3]
assert all(not G[i] for i in [7,5,3])
assert all(not (B*B-S)[i] for i in [3,1])
assert not U[1]
assert not (U*U-U[2]**2*B)[3]
idx=(13,11,9,7,5,3)
H=nmod_mat([[vec(k)[i] for k in idx]for i in (0,4,2,3)],13)
assert H==nmod_mat([[6,11,7,12,0,0],[2,6,0,0,0,0],[6,12,3,10,12,0],[6,7,2,10,10,12]],13)
assert vec(14)[1] and vec(3)[3] and vec(1)[8]==12
D=nmod_mat([[vec(i)[j]for i in (13,11)]for j in (0,4)],13)
assert int(D.det())==1
assert H*nmod_mat(6,1,[10,1,1,0,0,0],13)==nmod_mat(4,1,[0,0,10,4],13)
assert [(9*vec(13)[i]+vec(11)[i])%13 for i in (0,4,9)]==[0,11,7]
print('Jacobian rows and even obstruction 11,7 checked')
print(H)
for j,k in [(12,6),(11,4),(10,3),(9,5)]:
    a=(-1)**(13-j)*comb(14,j)*(13-j)
    assert a%13==0 and (a//13)%13==k
for j,k in [(1,6),(3,7),(5,6),(2,2)]:
    assert comb(6,j)%13==k
assert (7*2-1)%13==0 and (6*2-2)%13==10
for q in (3,9):
    assert pow(q,3,13)==1 and pow(q,5,13)!=1
print('Hermite rows 6,4,3,5, endpoint coefficients 6,7,6, tilt 2 and cube roots checked')
