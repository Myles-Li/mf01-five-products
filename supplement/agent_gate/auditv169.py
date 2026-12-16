"""Check the 27 relative equations and six short RHSs using original g, not shifted u."""
from pathlib import Path
import sys,os,ctypes
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import nmod_mpoly_ctx,prod,conv
from functools import lru_cache
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('enable assertions')
S=nmod_mpoly_ctx.get(('z','p','q','t','d','e','g'),13)
z,p,q,t,d,e,g=S.gens()
I=z**0;O=z*0
a=p;b=q
c=t-(10*a**3+3*a*b)/2
P=[I,a,b,c,d,e,g,z]+[O]*24
from lastgate import forms
F,L,J,E,Q=forms(P)
def power(N,d):
    U=[I]
    for _ in range(N):U=prod(U,P,d)
    return U
S0=power(7,16)
for j0 in range(13,17):S0[j0]-=p**13*S0[j0-13]/2
B0=power(10,8)
assert all(x==y for x,y in zip(prod(S0,S0,16),P))
assert all(x==y for x,y in zip(prod(B0,B0,8),S0))
h=F[9]/2-t*g
assert h.degrees()[6]==0 and not h.derivative(6)
assert not (h-h.subs({3:0}))%t
u=g+(h-h.subs({3:0}))//t
B=[t**j for j in range(7)]+[u,u**2]
W=[0,3,6,9,12,15,18,6,12]
def split(x):
    terms={}
    for m,v in x.to_dict().items():
        terms.setdefault((m[3],m[6]),{})[m[:3]+(0,m[4],m[5],0)]=v
    return {k:S.from_dict(y)for k,y in terms.items()}

def mixed(f):
    terms=split(f)
    while True:
        k=next((k for k in terms if min(k)>0),None)
        if k is None:break
        i,j=k
        x=terms.pop(k)
        for (m,n),v in split(h).items():
            a=(i-1+m,j-1+n)
            terms[a]=terms.get(a,O)-v*x
    return {k:v for k,v in terms.items()if v}
eq=mixed(F[18])
qt=mixed(t*F[18])
assert eq[(0,3)]==8 and qt[(7,0)]==4
assert all(j<3 or (i,j)==(0,3)for i,j in eq)
assert all(j>0 or i<=7 for i,j in qt)
@lru_cache(None)
def reduce(i,j):
    if i*j:rules=split(h);oo=(1,1);iv=I
    elif j>=3:rules=eq;oo=(0,3);iv=I/8
    elif i>=7:rules=qt;oo=(7,0);iv=I/4
    else:return t**i*g**j
    return sum((-v*iv*reduce(i-oo[0]+m,j-oo[1]+n)for (m,n),v in rules.items() if (m,n)!=oo),O)
def verify(f,target,weight):
    w,n=map(int,f.readline().split());assert w==weight
    entries=[{}for _ in W]
    for _ in range(n):
        i,Z,D,E,Q,v=map(int,f.readline().split())
        P=w-W[i]-7*Z-4*D-5*E-2*Q
        m=(Z,P,Q,0,D,E,0)
        assert 0<=i<9 and min(m)>=0 and m not in entries[i]and 0<v<13
        entries[i][m]=v
    residual=target-sum((v*S.from_dict(k)for v,k in zip(B,entries,strict=True)),O)
    assert not sum((v*reduce(*m)for m,v in split(residual).items()),O)
with (here/'relative169.txt').open()as f:
    assert list(map(int,f.readline().split()))==[9,27,*W]
    for i in [17,21,25]:
        for m,v in enumerate(B):verify(f,v*F[i],i+W[m])
        print('Block',i,'OK',flush=True)
    assert not f.read().strip()
with (here/'targets169.txt').open()as f:
    for v,k in zip([I,c,d,e,g,z],[0,3,4,5,6,7],strict=True):verify(f,v,k)
    assert not f.read().strip()
    print('Six RHS rows OK')


def red(f):
    return sum((v*reduce(*m)for m,v in split(f).items()),O)
J,E,Q=[[red(x) for x in col] for col in (J,E,Q)]
D=sum((red(E[i]*Q[(i+1)%3]-E[(i+1)%3]*Q[i])*J[(i+2)%3] for i in range(3)),O)
with (here/'det169.txt').open()as f:
    verify(f,D,82)
    assert not f.read().strip()
    print('determinant row OK')
