"""Back-substitute the six recovered coordinates and use original high rows."""
from pathlib import Path
import ctypes,os
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
from flint import nmod_poly,ctx
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
raw=Path(__file__).with_name("final.coeff").read_bytes()
k=12111
assert len(raw)==14*k and max(raw)<13
D,_,*T=[nmod_poly(list(raw[j:j+k]),13)for j in range(0,len(raw),k)]
H,C=T[:6],T[6:]
s=nmod_poly([0,1],13)
I=1+s*0
O=0*s
def remove(M,f):
    while(g:=M.gcd(f)).degree()>0:M=M//g
    return M
m=D
for h in H:m=remove(m,h)
E=D//m
assert m*E==D and m.gcd(E)==I
roots=sorted(((int(x)+2)%13,i)for x,i in E.roots())
print("D, m, E degrees",D.degree(),m.degree(),E.degree(),"b-exceptions",roots)
assert roots==[(0,16),(5,1),(6,2),(9,10),(10,12),(11,14)] and E.degree()==sum(i for x,i in roots)
assert m.degree()==6334
def get(h,c):
    g,a,_=h.xgcd(m);assert g==I
    r=(a*c)%m
    assert not (h*r-c)%m
    return r
c,d,f,h,v,u=[get(y,z)for y,z in zip(H,C)]
b=2+s
def conv(P,Q,i):return sum((P[k]*Q[i-k]for k in range(max(0,i-len(Q)+1),min(len(P),i+1))),O)%m
def root(V,D):
    x=[I]
    for i in range(1,D+1):x.append((7*(V[i]-conv(x,x,i)))%m)
    return x
H=[I,I,b,c,d,f,h]
W=[conv(H,H,i)for i in range(7)]+[v]
P=W+[O]*5+[(-u*w)%m for w in W]+[O]*12
assert len(P)==33
S=root(P,16)
G=[(conv(S,S,i)-P[i])%m for i in range(33)]
assert not any(G[:17])
g=(-G[19])%m
end=(pow(g,13,m)-sum((pow(x,13,m)*pow(u,19-i,m)for i,x in enumerate(W)),O))%m
endfactor=m.gcd(end)
assert endfactor.degree()==27 and not g%endfactor
print("endpoint alone leaves degree",endfactor.degree(),"dividing gamma")
G[19]=O
B=root(S,8)
J=[(conv(B,B,i)-S[i])%m for i in range(17)]
assert not any(J[:9])
L=[]
for i in range(4):L.append((G[20+i]-conv(B,L,i))%m)
R=[(G[20+i]-conv(B,L,i))%m for i in range(10)]
assert not any(R[:4])
F=[J[9],G[17],G[18],(L[1]-7*B[1]*L[0])%m,(R[5]-B[1]*R[4])%m]
z=m
print('individual gcd degrees', [x.gcd(m).degree()for x in F])
for name,t in zip([9,17,18,21,25],F):
    z=z.gcd(t)
    print("after F",name,z.degree())
for name,t in zip(["gamma","u","v"],[g,u,v]):
    z=remove(z,t)
    print("after nonzero",name,z.degree())
if z.degree()>0:
    end=(pow(g,13,z)-sum((pow(x,13,z)*pow(u,19-i,z)for i,x in enumerate(W)),O))%z
    z=z.gcd(end)
    print("after endpoint",z.degree())
if z.degree()>0:
    print(z.factor())
assert z==I

