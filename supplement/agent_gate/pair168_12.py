"""Exact F13[x] coefficient and residue tests for g small, M reducing to a square."""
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

R=T.get(('e','c','b','a'),13)
e,c,b,a=R.gens()
I,O=a**0,a*0
def LC(m=1):
    M=[I,O,b,c]+[e*a**i for i in range(10)]
    M[13]-=a**13
    h=[I];d=[I]
    for i in range(1,14):
        h.append((M[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        d.append((h[i]-sum(d[k]*d[i-k]for k in range(1,i)))/2)
    return h,d
h,d=LC()
def ev(F):return F.compose(a,b,c,O)
def lt(f):return f.monomial(0)
def wt(m):return sum((4-i)*e for i,e in enumerate(m))
def div(a,b):return all(s>=t for s,t in zip(a,b))
def lcm(a,b):return tuple(map(max,a,b))
def mul(a,b):return R.from_dict({tuple(s-t for s,t in zip(a,b)):1})
def groebner(eq,target,maxw):
    piv={}
    g={}
    ls={}
    ls1=[]
    def reduce(f):
        while f:
            m=lt(f)
            if m not in piv:
                for i in ls1:
                    if div(m,ls[i]):
                        piv[m]=mul(m,ls[i])*g[i]
                        break
                else:return f
            f-=piv[m]*f.leading_coefficient()
        return f
    queue={w:[] for w in range(maxw+1)}
    for f in eq:queue[wt(lt(f))].append(f)
    for w in range(maxw+1):
        for f in queue[w]:
            if isinstance(f,tuple):
                i,j,m=f
                if any(k!=i and k!=j and div(m,ls[k]) and lcm(ls[i],ls[k])!=m and lcm(ls[j],ls[k])!=m for k in ls1):continue
                f=mul(m,ls[i])*g[i]-mul(m,ls[j])*g[j]
            f=reduce(f)
            if not f:continue
            n=lt(f)
            i=len(g)
            ls[i]=n
            g[i]=f/f.leading_coefficient()
            for j in ls1:
                m=lcm(n,ls[j])
                if wt(m)<=maxw:queue[wt(m)].append((i,j,m))
            ls1.append(i)
        for f in target:
            if wt(lt(f))==w:
                print("w",w,"red=",bool(reduce(f)),"basis",len(g),"piv",len(piv),flush=True)
    return g,piv,reduce

g,piv,red=groebner(h[9:12],[],25)
assert not red(a*h[12]**2)
print('ideal a*h12^2 verified',len(g),len(piv))
# a=0,c!=0
def sub(f):return f.compose(e,c,b,O)
H=sub(h[9])//c
G1,G2=[H.resultant(sub(p),1)for p in h[10:12]]
assert G1.gcd(G2)==b*e**2*(e-4*b*b)**2
assert H==2*(e*b+11*c*c+5*b**3)
for p in [h[12],h[13],d[5]]:
 print("b=1",p.compose(4*I,c,I,O)%(c*c-11))
assert h[12].compose(4*I,c,I,O)%(c*c-11)==8*I
assert h[13].compose(4*I,c,I,O)%(c*c-11)==-c
assert d[5].compose(4*I,c,I,O)%(c*c-11)==-c
# b^5=8
K=b**5-8
M=6*b**4
assert K.gcd(M-5)==I and K.gcd(M-6)==b-8
print('eliminated to b=8')
R=T.get(('a','b','c','e'),13)
a,b,c,e=R.gens()
I,O=a**0,a*0
def LC(m=1):
    M=[I,O,b,c]+[e*a**i for i in range(11)]
    M[13]-=a**13
    h=[I];d=[I]
    for i in range(1,15):
        h.append((M[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        d.append((h[i]-sum(d[k]*d[i-k]for k in range(1,i)))/2)
    return h,d
h,d=LC()
def ev(F):return F.compose(a,b,c,O)

from flint import nmod_mat as M
x0=[0,8,9,4*8*8]
y0=[1,-3,2,0]
print("at",x0,[g0(*x0)for g0 in h[9:]+d[5:8]])
print("at",y0,[g0(*y0)for g0 in h[9:]+d[5:8]])
K=M([[int(g0.derivative(i)(*x0))for i in range(4)]for g0 in [h[9],h[10],h[11],d[5],h[13]]],13)
print(K)
v=M(K.tolist()[:4],13).inv()*M([[0],[0],[(-5*h[12](*x0))%13],[(-2*(d[6](*x0)-d[6](*y0)))%13]],13)
print("v",v,"h13 shift",M([K.tolist()[4]],13)*v)
def ct(B,D=1):
    z=Poly([0,1],169)
    W=(1-D*z)**14*(1+14*D*z+(B+105*D*D)*z**2)
    U=[z[1]]
    for i in range(1,15):U.append((W[i]-sum(U[k]*U[i-k]for k in range(1,i)))/2)
    return [int(f)for f in U]

assert ct(-3)[9:12]==[13,39,13]
assert (ct(-3+13,D=-2)[9]-ct(-3,D=-2)[9])%169
for i in [9,10,11,12]:
    assert h[i].compose(I,b-3,2-b,O)%(b**3)==7*b**2
assert h[13].compose(I,b-3,2-b,O)%(b**2)==5*I
assert d[5].compose(I,b-3,2-b,O)%(b**2)==6+8*b
print("negative-side response checked")
a0=M(K.tolist()[:4],13).inv()*M([[0],[0],[0],[8]],13)
assert int(K[4,0])==4
assert M([K.tolist()[4]],13)*v==M([[6]],13)
assert M([K.tolist()[4]],13)*a0==M([[0]],13)
print("q-dependent shift",a0)
p2=(-2**17*2)%13
p3=(-2**17*(8+8*2))%13
e3=pow(4,-1,13)*(p2-p3)%13
e5=pow(10,-1,13)*(7*p3-e3)%13
e6=pow(16,-1,13)*(p3-p2)%13
print("p2,p3,e3,e5,e6",p2,p3,e3,e5,e6)

assert (e6-7*e5)%13==10
# Negative-side local derivative of L, using R3± first.
# E6,E5,E3 = (4,8,8), R'(+-1)=0, R2±=0.
X=Poly([0,1],13)
g=X**6*4+X**5*8+X**3*8
# even part R''/2=0=12E6+4E4, hence E4=-3E6, E2=-3E6-2E4
g+=X**4*(-12)+X**2*12
g+=X*(-5*8-3*8)
assert not g.derivative()(1) and not g.derivative()(-1)
f=Poly([],13)
for i in range(7):f+=g[i]*(-1-X)**i
print('negative-side Taylor',f)
# y=−x−1, R3=−2^17 h13, m=(30*R3-R5-2*(8R3-R4))/16
m=(14*int(f[3])+2*int(f[4])-int(f[5]))*pow(16,-1,13)%13
assert m==3 and int(f[3])==(-2**17*5)%13
assert int(f[2])==0
assert 8*m*pow(16,-1,13)%13==8
print("E6-E5/2 test",10,8)
