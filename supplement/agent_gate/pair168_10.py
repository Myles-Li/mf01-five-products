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

def ps(F):return F.compose(O,b,O,e)
def ms(F):return F.compose(O,I,O,O)
def dl(F):return a*ps(F.derivative(0))+c*ps(F.derivative(2))
def md(F):return 9*ms(F.derivative(2))-9*ms(F.derivative(0))
def sm(x):return int(x(0,0,0,0))
def red(y):return ms(y)
F=ps(h[10])-8
D=ps(d[6])-3
Q=ps(h[12]+4*d[2])-8
Y=[dl(h[9])+1,dl(d[5])-4+2*D,dl(h[11])-9+5*(ps(h[12])-7)]
def cross(v,u):
 return [v[1]*u[2]-v[2]*u[1],v[2]*u[0]-v[0]*u[2],v[0]*u[1]-v[1]*u[0]]
U=[z.derivative(0)for z in Y];V=[z.derivative(2)for z in Y];W=[ps(z)for z in Y]
N=cross(U,V)
G=sum(i*j for i,j in zip(W,N))

r3=h[13]+d[2]*h[11]+d[3]*h[10]+d[4]*h[9]
r2=h[14]+d[2]*h[12]+d[3]*h[11]+d[4]*h[10]
cond=dl(r3)-md(r3)+6*(ps(r2)-ms(r2))
V2=W[0]*V[1]-W[1]*V[0]
U2=U[0]*W[1]-W[0]*U[1]
K=-V2*cond.derivative(0)-U2*cond.derivative(2)+ps(cond)*N[2]
Z=F.resultant(G//e,3)

def inv3(f,M):
    u,v=f,M;x,y=I,O
    while v:
        q=u//v
        u,v=v,u-q*v
        x,y=y,x-q*y
    assert u.is_constant() and u
    return x/u(0,0,0,0)
def first():
    def sub(f):return f.compose(I,b,c,4*b*c)
    u=sub(h[9])//c;v=sub(h[11])//c
    R0=b**6+7*b**5+8*b**4+7*b**3+9*b**2+7*b+5
    M=u.resultant(v,2)
    assert M==10*b**2*(b+3)*(b-2)*R0
    V=v-(3*b**2+b)*u/9
    Z=V.derivative(2);Y=Z*c-V
    assert M.gcd(Z)==b
    for f in [b+3,b-2,R0]:
        c0=(Y*inv3(Z,f))%f
        def e0(x):return sub(x).compose(I,b,c0,O)%f
        H=e0(h[10]);D=e0(d[6]);Q=e0(h[12]+d[2]*h[10]/2);E=e0(h[13]+d[3]*h[10])
        print("f,c0,H,D,Q,E",f,c0,H,D,Q,E)
        if f!=R0:
            assert not H;continue
        tests=[(H/8)**3-(D/3)**5,(H/8)**6-(Q/8)**5,E,(E/6)**10+(H/8)**13]
        assert all(f.gcd(z)==I for z in tests)
    print("off-center tests passed")
def even():
    assert N[2]==3*b*e*(b*b+e) and N[0]==7*e*(b**4+6*b*b*e+7*e*e)
    assert F==8*b**5+10*b**3*e+b*e**2+5
    Z=F.resultant(G//e,3)
    R0=b**13+7*b**12+5*b**11+7*b**10+8*b**9+b**8+3*b**7+7*b**6+11*b**5+10*b**4+b**3+4*b**2+2*b+10
    assert Z==8*b*(b-1)**3*R0
    assert F.compose(O,I,O,e)==e*(e-3) and G(0,1,0,3)
    print("even supports",Z)
    for f in [D,Q,N[2],K]:
        print("gcd",F.resultant(f,3).gcd(R0))
        assert F.resultant(f,3).gcd(R0)==I
    print("D,Q",D,Q,'R condition',cond)
    def A(p,td,h12):return -2*(p-td+6*(h12+8*td))
    AA=A(9-5*(ps(h[12])-7),ps(d[2]),ps(h[12]))
    BB=A(9,ms(d[2]),ms(h[12]))
    assert 9*(AA+BB)/2-81*(ps(d[2])+ms(d[2]))==4*Q
    assert 18*(-(ps(h[12])+8*ps(d[2])-(ms(h[12])+8*ms(d[2]))))-162*(ps(d[2])-ms(d[2]))==8*Q

def responses():
    for x0 in [0,5,-5]:
        def W(z,C):
            return (1-x0*z)**13*(1+13*x0*z+(1+91*x0*x0)*z**2+(C+13*x0+455*x0**3)*z**3)
        z=Poly([0,1],169)
        def data(k):
            v=W(z,k)
            h=[z[1]];d=[z[1]]
            for i in range(1,12):
                h.append((v[i]-sum(h[j]*h[i-j]for j in range(1,i)))/2)
                d.append((h[i]-sum(d[j]*d[i-j]for j in range(1,i)))/2)
            return list(map(int,[h[9],d[5],h[11]]))
        X=data(0);Y=data(13)
        assert all(not x%13 for x in X)
        assert [((v-w)//13)%13 for v,w in zip(Y,X)]==[10,12,1]
        k=(-X[0]*4)%169
        z0=data(k)
        assert z0[0]==0
        phi,psi=z0[1]//13,z0[2]//13
        print("center",x0,"phi,psi",phi,psi)
        assert phi==(-6*x0**9-2*x0**7+4*x0**3)%13
        assert psi==(-3*x0**11+2*x0**9-6*x0**7+x0**5-2*x0**3)%13
    x=Poly([0,1],13)
    y=x*x-1
    J5=-2*(y**8//((x-1)**5))%(y**4)
    J6=-2*(y**8//((x-1)**6))%(y**4)
    assert [int(J5[i])for i in [7,6,5,3]]==[7,7,5,8]
    assert [int(J6[i])for i in [7,6,5,3]]==[1,8,11,1]
    print("two J responses",J5,J6)
if __name__=="__main__":
    responses()
    first()
    even()
