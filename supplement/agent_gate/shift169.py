"""Checks for the pure-shift finite endpoint, both orders 13. Single process."""
import ctypes, os
if os.name=='nt':
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:
    raise RuntimeError("enable assertions")
from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly as Poly, nmod_mat
R=fmpq_mpoly_ctx.get(('a','b'))
a,b=R.gens()
def roots(w):
    c=[w[0]]
    for j in range(1,len(w)):
        c.append((w[j]-sum(c[i]*c[j-i] for i in range(1,j)))/2)
    return c
w=[a**0,13*a**0,a+91,b+13*a+455]+[a*0]*13
for _ in range(13):
    for j in range(16,0,-1):
        w[j]-=w[j-1]
h=roots(w)
d=roots(h)
assert w[1]==0 and w[2]==a and w[3]==b
r=a**3-3*b*b
for F,G,jet in [
    (h[9],10*b*r,[5,6,7]),
    (h[10],8*a*a*r,[11,2,6]),
    (h[11],a*b*r,[10,9,2]),
    (h[12],(-6*a**3-3*b*b)*r,[7,12,9]),
    (d[5],-a*b,[11,1,8]),
    (d[6],3*a**3+6*b*b,[7,1,1]),
    (d[7],9*a*a*b,[6,6,1])]:
    t={(m,n):int(c.p)*pow(int(c.q),-1,169)%169 for (m,n),c in (F-G).to_dict().items()}
    assert all(k%13==0 for k in t.values())
    assert [t.get(i,0)//13 for i in ((0,0),(1,0),(0,1))]==jet
print("mod 169 local jets verified")
R=nmod_mpoly_ctx.get(('a','b'),13)
a,b=R.gens()
h=roots([a**0,0*a,a,b]+[a*0]*13)
r=a**3-3*b*b
beta=6*a**5*b+4*a*a*b**3
assert 2*h[13]==beta and h[13]%r==11*a*a*b**3
T=[6*b,10*a*a,a*b,4*a**3+9*b*b,0*a,6*a**4+12*a*b*b,11*a**3*b,3*a**5+7*a*a*b*b]
for j in range(9,17):
    v=sum(h[k]*h[j-k] for k in range(j-8,9))+beta*{13:a**0,15:a,16:b}.get(j,a*0)
    assert v==T[j-9]*r
    assert all(m>=2 or n>=1 for m,n in T[j-9].to_dict())
# r0=a^3/b^2, p=a^2/b, beta=p^13(6/r0^7+4/r0^8)
assert beta*a**24*b**13==a**26*(6*a**3*b**14+4*b**16)
print("weight-13 counterterm and all eight residual coefficients verified")
from flint import nmod_poly as Poly,nmod_mat
x=Poly([0,1],13);Y=x*x-1;S=Y**8;B=Y**4
def col(f):
 g=f%S;l,e=divmod(g,B)
 return [int(w[i]) for w,i in [(g,15),(g,14),(g,13),(l,3),(e,7),(l,4),(l,2),(l,1),(e,6),(e,5),(e,3)]]
def P(i):return S**2//(x-(1 if i>0 else -1))**abs(i)
bases=[P(9),P(-9),P(-10),x**13*Y**3,x**13];C=nmod_mat([col(q)[:5]for q in bases],13).transpose().inv()

def correct(f):
 a=[int(b)for b in (-C*nmod_mat(5,1,col(f)[:5],13)).entries()]
 return a+col(f+sum(c*b for c,b in zip(a,bases)))[5:]


for H in (8,11):
    wave=lambda s:s*8*H*P(9*s)+H*P(10*s)
    G0=-2*sum(wave(s)%S for s in [1,-1])
    U0=G0//B
    assert G0==-20*H*Y**6
    f=(x-1)**2
    CA=(G0//f)/2-((wave(-1)//f)%S)-(B//f)*U0/4
    rows=[correct(g) for g in (-2*P(11),-2*P(12),CA)]
    assert [(r[3],r[7]) for r in rows]==[(11,9),(3,5),(0,11 if H==8 else 7)]
    b5=int((B//f)[5])*pow(4,-1,13)%13
    b3=int((B//f)[3])*pow(4,-1,13)%13
    assert b5==7 and (b3+2*b5)%13==0
    assert int((Y**3//f)[3])==2
    l4=int(U0[4])
    coeff=[(2*l4*r[7]-l4*l4*j)%13 for r,j in zip(rows,[0,0,b5])]
    if H==8:
        assert coeff[0]==6 and (coeff[1]*7+coeff[2])%13==1
        assert (11*4+8)%13==0 and (6*4+1)%13==12
    else:
        assert (coeff[1]-coeff[0]*pow(11,-1,13)*3)%13==11 and coeff[2]==7
        assert (11*(12-2)+7)%13==0 and (11*(9-3*6-2))%13==9
    print("H =", H,"correction columns checked")
z=(x*Y**3-2*x**13)%B
assert [int(z[j])for j in (7,5,3)]==[0,9,9]
r=[(-2*S//(x-1)**j)%B for j in range(5,8)]
W=[[int(f[j])for j in (7,6,5,3)]for f in r]
assert W==[[7,7,5,8],[1,8,11,1],[4,5,10,9]]
assert [[(a[i]-a[0]*pow(7,-1,13)*W[0][i])%13 for i in (2,3)]for a in W[1:]]==[[1,11],[9,10]]
print("J and E odd projections checked")
z=2*(1-x**11)*(1+x)**13+(1+x**11)*(1-x)**13
assert (x**25-1).gcd(z)==x-1
print("H = 0 obstruction gcd:", (x**25-1).gcd(z))
def solve(M,b):
    return [int(z)for z in (nmod_mat(M,13).inv()*nmod_mat(len(b),1,b,13)).entries()]
assert solve([[6,0],[6,2]],[20,16*11])==[12,0]
assert (8*12*pow(7,-1,13))%13==10
assert solve([[6,0],[6,2]],[4+42+6,16*6+42+18])==[0,0]
assert [(-42*c+12*d)%13 for c,d in [(1,9),(-2,10)]]==[1,9]
print("opposite centers: J direction (1,9)")

from flint import fmpq_poly
x=fmpq_poly([0,1])
Y=x*x-1
H=(13*Y**12).integral()
Z=35*x-35*x**3+21*x**5-5*x**7
assert H%Y**4==Z*H(1)/16
assert x*Y**3+Z/5==6*x**5/5-4*x**3+6*x
print("exact odd ratio -10/3 by Hermite interpolation checked")
