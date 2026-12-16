"""Independent finite non-square audit; ordinary powers and truncated jets."""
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


R=T.get(('x','t','z'),13)
x,t,z=R.gens()
O=x*0;I=x**0
def divexact(f,g):
    q=f//g
    assert q*g==f
    return q
def tr(f):return f
def mul(*A):
    g=I
    for a in A:g=tr(g*a)
    return g
def powr(A,n):
    z=I
    while n:
        if n%2:z=mul(z,A)
        n//=2
        if n:A=mul(A,A)
    return z
def co(f,i,k=0):
    return R.from_dict({tuple(0 if j==k else v for j,v in enumerate(m)):a for m,a in f.to_dict().items()if m[k]==i})
def c(f,i):return co(f,i)
def stem(f):return divexact(f-f%x**13,x**13)
def root(S,n):
    # Leading monic S of degree 2n. Compute upper part by 7th power of reverse.
    top=sum(c(S,2*n-i)*x**i for i in range(n+1))
    Q=I
    for i in range(7):Q=mul(Q,top)%x**(n+1)
    B=sum(c(Q,i)*x**(n-i)for i in range(n+1))
    assert not divexact((mul(B,B)-S)-((mul(B,B)-S)%x**n),x**n)
    return B
def gate(S):
    B=root(S,8)
    a=c(B,7)/2
    def proj(H):
        H=tr(H-mul(c(H,8),B))
        return [c(H,6),c(H,5),tr(c(H,3)-a*c(H,4))]
    def div(X):
        L=tr(X//B)
        L-=c(L,0)
        R0=tr(X-mul(B,L))
        assert not tr(X%B-(R0-mul(c(R0,8),B)))
        return [tr(c(L,3)-a*c(L,4)),tr(c(R0,7)-2*a*c(R0,8))],L,proj(R0)
    J=mul(B,B)-S
    return c(J,7),proj(J),proj,div
def par(E,Q):return [tr(E[0]*Q[i]-E[i]*Q[0])for i in (1,2)]
def parent(D):return D**2
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3)]

def gcd(seq):
    h0=O
    for f in seq:h0=h0.gcd(f)
    return h0
def strip(f,g):
    while f and f.gcd(g)!=I:f=divexact(f,f.gcd(g))
    return f
W=sum(comb(13,i)//13*(-1)**(13-i)*x**(2*i)for i in range(1,13))
V=(x-1)*(x*x-1)**12
H1=sum((13*comb(12,i)*(-1)**(12-i)//13)*pow((2*i+1),-1,13)*x**(2*i+1)for i in range(6))
def A1(D,P0=None,sign=1):
    F,j,proj,div=gate(x**13*D); assert not F
    E=proj(D**2)
    tri=[D**24%x**13 if P0 is None else P0,(W*D**2)%x**13,V.compose(sign*x,t,z)%x**13]
    M=[div(q)[0]for q in tri]
    v=cross(*zip(*M))
    xx=sum(c*d for c,d in zip(v,tri))
    r,L,_=div(xx)
    assert not any(r)
    y=par(E,proj(L**2))
    return E,j,M,v,y
def curves():
    for name,a,b in [('l',I*(-3),t),('q',t,-(t*t+10*t+2)/2),('d',t-2,1-2*t),('r',2*t-1,t*t-2*t)]:
        yield name,x**3+a*x*x+b*x-1-a-b
def runA():
    for name,D in curves():
        E,j,M,v,g=A1(D)
        assert strip(gcd(par(E,j)),c(D,0))==I
        bad=strip(gcd(v),c(D,0))
        assert bad==(t-3 if name=='q'else I)
        G=strip(gcd(g),bad*c(D,0))
        assert G.gcd(mul(*v))==I
        print(name,'exception',bad,'regular',G.factor())
        if name in ['d','r']:assert G==I
    for a in (-3,5,-2):
        b=-1-a
        E,j,M,v,g=A1(x*(x*x+a*x+b),b*x**11-2*a*x**12)
        assert all(v)and any(g)
        print(a,M,v,g)

    for p in [x**12,(9+12*t+12*t*t+2*t**3)*x**12+(3+t)*x**11+(11+8*t)*x**10+x**9]:
        E,j,M,v,g=A1(x*x*(x+1),p,-1)
        assert gcd(g)==I and gcd(v)==I
        print('quartic',p,M[1:],g)
    D=(x*x-1)*(x+3)
    _,_,M,_,_=A1(D)
    assert M==[[4,8],[11,9],[0,0]]
    F,j,proj,div=gate(x**13*D)
    E=proj(D**2)
    r,L,_=div((7*D**24+W*D**2+t*V)%x**13)
    assert not any(r) and par(E,proj(L**2))==[9*t+2,6*t+4]
runA()

def gauss(mat,n):
    m=[r.copy()for r in mat]
    piv=[]
    for j in range(n):
        r=len(piv)
        k=next((idx for idx in range(r,len(m))if m[idx][j]),None)
        if k is None:continue
        m[r],m[k]=m[k],m[r]
        p=inv(m[r][j])
        m[r]=[tr(f*p)for f in m[r]]
        for i in range(len(m)):
            if i!=r and m[i][j]:
                m[i]=[tr(w-m[i][j]*v)for w,v in zip(m[i],m[r])]
        piv.append(j)
    return m,piv
def field(f):
    global tr,inv
    tr=lambda p:((O+p)%z**3)%f
    def inv(p):
        y=powr(p,13**f.degrees()[1]-2)
        assert tr(p*y)==I
        return y
def alone(H):
    return H.compose(I,t,z)
def inverse2(D):
    # 2D*A = 1 modulo x^13. The thirteenth power of D drops z modulo z^3.
    A=tr(powr(D,12)*inv(2*powr(c(D,0),13)))%x**13
    assert tr(2*D*A)%x**13==1
    return A
def acollide(direction):
    D=(x*x-1)*(x+3)+sum(z*y*x**i for i,y in enumerate(direction[:3]))
    g,u,m,l=[z*y for y in direction[3:]]
    A=inverse2(D)
    Au=mul(A,stem(V))%x**13
    T=mul(g,A)+mul(u,Au)
    S=x**13*D+T
    N=mul(D,D)+2*stem(mul(D,T))
    Z=tr(V+l*W*N-m*A**2-2*g*A*Au-u*Au**2)%x**13
    F,_,proj,div=gate(S)
    R0,L,E=div(Z)
    EE=[tr(y-u*k)for y,k in zip(proj(N),E)]
    return [F,*R0,*par(EE,proj(mul(L,L))),g+u-2*alone(D)**2]

def reversejet():
    global tr
    field(t)
    cols=[[co(f,1,2)for f in acollide([O+int(j==i)for j in range(7)])]for i in range(7)]
    r=acollide([1,1,0,0,0,0,0])
    assert all(not co(f,k,2)for f in r for k in range(2))
    cols.append([co(f,2,2)for f in r])
    M,piv=gauss([list(w)for w in zip(*cols)],7)
    assert piv==[0,2,3,4,5,6] and [row[-1]for row in M]==[12,10,4,1,5,4]
    assert [row[1]for row in M]==[12,0,0,0,0,0]
    assert 9**2%13==3 and 8*12%13==5
    print('exceptional jet',M,piv)
    tr=lambda x:x
reversejet()

def regular(D0,vc,direction):
    D=tr(D0+z*sum(d*x**i for i,d in enumerate(direction[:3])))
    alpha=tr(-vc[1]*inv(tr(4*powr(c(D0,0),26)*vc[0]))+direction[3]*z)
    tau=tr(-vc[2]*inv(tr(4*powr(c(D0,0),26)*vc[0]))+direction[4]*z)
    g=tr(2*alone(D)**2)
    assert g==tr(2*z*z*sum(direction[:3])**2)
    A0=inverse2(D)
    C=tr(alpha*W*D**2+tau*V-A0**2)
    A=tr(A0+g*A0*stem(C))%x**13
    assert tr(2*D*A-1-g*stem(C))%x**13==0
    S=tr(x**13*D+g*A0)
    N=tr(D**2+2*stem(g*D*A0))
    F,_,proj,div=gate(S)
    Z=tr(A**2-alpha*W*N-tau*V-g*alpha*H1)%x**13
    constraints,L,_=div(Z)
    return [F,*constraints,*par(proj(N),proj(mul(L,L)))]
def ara():
    global tr
    for name,D in list(curves())[:2]:
        _,_,M,V0,g=A1(D)
        p=strip(gcd(g),gcd(V0)*c(D,0))
        for f,exp in p.factor()[1]:
            field(f)
            vc=list(map(tr,V0));base=tr(D)
            def run(h):
                Y=regular(base,vc,h)
                assert all(not co(i,0,2)for i in Y)
                return Y
            cols=[[co(q,1,2)for q in run([int(i==j)for j in range(5)])]for i in range(5)]
            mat=[list(col)for col in zip(*cols)]

            echelon,piv=gauss(mat,5)
            ker=[]
            for k in range(5):
                if k in piv:continue
                u=[O]*5;u[k]=I
                for i,l in enumerate(piv):u[l]=-echelon[i][k]
                ker.append(u)
            def second(d):
                Y=run(d)
                assert all(not co(i,1,2)for i in Y)
                M,_=gauss([r+[co(q,2,2)]for q,r in zip(Y,mat)],5)
                return [r[-1] for r in M[len(piv):]]
            print('regular',name,'factor degree',f.degrees()[1],'first rank',len(piv))
            if len(ker)==1:assert any(second(ker[0]))
            else:
                assert len(ker)==2 and f==t
                u,vv=ker
                Z0=second(u);Z1=second(vv)
                Z2=second([i+j for i,j in zip(u,vv)])
                forms=[c0*x**2+(c2-c1-c0)*x+c1 for c0,c1,c2 in zip(Z0,Z1,Z2)]
                assert gcd(forms)==I and any(Z0)
                print('two quadratics',forms)
            tr=lambda p:p
ara()
