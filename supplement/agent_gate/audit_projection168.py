"""Projection audit in characteristic 13, independent gate reconstruction."""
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


def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*f*det([r[:i]+r[i+1:]for r in A[1:]])for i,f in enumerate(A[0]))
def sol(A,b):
    return [det([r[:i]+[f]+r[i+1:]for r,f in zip(A,b)])for i in range(len(A))]
def modnone(f):return f
def gate(P,mod=modnone):
    # P is a dict, integer ordinary degrees.
    O=P[32]*0
    def red(x):return mod(O+x)
    def shift(f,n):return {i+n:t for i,t in f.items()}
    def add(f,g,w=1):return {j:red(f.get(j,O)+w*g.get(j,O))for j in set(f)|set(g)}
    def section(f,lo,hi):return {j:t for j,t in f.items()if lo<=j<=hi}
    def mul(f,g,low=0):
        h={}
        for i,x in f.items():
            if x:
                for j,y in g.items():
                    if i+j>=low and y:h[i+j]=h.get(i+j,O)+x*y
        return {i:red(x)for i,x in h.items()}
    def square(f):return mul(f,f)
    assert P.get(31,O)==0
    # First 16 descending terms P^7, first 8 descending terms P^10.
    def upper(n,d):
        h={0:O+1}
        for j in range(1,n+1):
            h=mul(h,P,32*j-d)
        return shift(h,d-32*n)
    S=upper(7,16)
    B=upper(10,8)
    G=add(square(S),P,-1)
    J=add(square(B),S,-1)
    assert not any(t for j,t in G.items() if j>=16)
    assert not any(t for j,t in J.items() if j>=8)
    L={}
    R=section(G,0,12)
    for j in range(4,-1,-1):
        t=R.get(j+8,O)
        R=add(R,shift(B,j),-t)
        if j:L[j]=t
    Q=square(L)
    Q=add(Q,B,-Q.get(8,O))
    F=[J.get(7,O),G.get(15,O),G.get(14,O),G.get(13,O),L[3],R.get(7,O)]
    V=[[x.get(i,O) for x in [J,R,Q]] for i in [6,5,3]]
    return F,V,[L[i]for i in [4,3,2,1]]

def center(s,b,v,g,C,F,E,U,mod=modnone):
    # Direct multiplication by (X-s)^12(X^13-(U-s^13))((X-s)M+v)
    O=s*0
    I=O+1
    M={6:I,4:b,3:C,2:2*I,1:E,0:F}
    A={j:mod(M.get(j-1,O)-s*M.get(j,O))for j in range(8)}
    A[0]=mod(A[0]+v)
    P={13:mod(-g)}
    for j in range(13):
        for i,x in A.items():
            term=mod(comb(12,j)*(-s)**(12-j)*x)
            P[13+i+j]=mod(P.get(13+i+j,O)+term)
            P[i+j]=mod(P.get(i+j,O)-(U-s**13)*term)
    return gate(P,mod)

R=T.get(('s','b','v','g','z'),13)
s,b,v,g,z=R.gens()
I=s**0;O=0*s
def wtred(x):
    return R.from_dict({m:c for m,c in x.to_dict().items() if m[0]+2*m[1]+sum(m[2:])<=3})
def e2(x):return x%(z**3)
def trim(x):return x%(z**2)
def coeff(f,k):
    return R.from_dict({(*m[:-1],0):a for m,a in f.to_dict().items()if m[-1]==k})
def pert(seq,j,y):
    q=list(seq)
    q[j]+=y
    return q
def first(F):return [F[i]for i in [3,2,0,1]]
def response(arg):
    K=[]
    for i in range(4,8):
        Q=first(center(*pert(arg,i,z),mod=trim)[0])
        K.append([coeff(f,1)for f in Q])
    return [list(row)for row in zip(*K)]
def init():
    J=response([O]*8)
    print('centred Jacobian',J)
    X=[O]*4
    for _ in range(3):
        F0=first(center(s,b,v,g,*X,mod=wtred)[0])
        X=[x-t/det(J)for x,t in zip(X,sol(J,F0))]
    F,T,_=center(s,b,v,g,*X,mod=wtred)
    print('C,F,E,U weight 3',X)
    print('F21,F25',F[-2:])
    print('T1,T2 weight 3',T[:2])
    C0,F0,E0,U0=X
    assert not any(first(F))
    assert C0==8*s*v**2+2*s*v*g+8*v+11*g
    assert F0==5*b+8*v**2+12*v*g+7*g**2
    assert E0==5*s**2*v+8*b*g+8*v**3+8*v**2*g+11*v*g**2+8*g**3
    assert U0==2*s**2*v+v**3+6*v**2*g+7*v*g**2+5*v*b+2*g**3
    X0=v*(b-10*s**2)
    Y0=g*b
    assert F[-2]==10*X0+11*Y0+12*v**3+6*v**2*g+v*g**2+8*g**3
    assert F[-1]==3*X0+Y0+6*v**3+8*v**2*g+4*v*g**2+6*g**3
    assert T[0]==[6*v*v+g*g,10*v*v+8*v*g+6*g*g,6*v*v+4*v*g]
    assert [R.from_dict({m:c for m,c in p.to_dict().items()if m[0]+2*m[1]+sum(m[2:])<=2}) for p in T[1]]==[g,8*g,12*g]
    for (A,B,C),expect in zip([(6,10,6),(1,6,0),(0,1,0)],(3,10,9)):
        expected=((12*A-C)**2-4*(8*A-B)*(12*B-8*C))%13
        print('projective resultant',expected)
        assert expected==expect
def axes(B):
    base=[s,B*s**2,O,O,O,11*s**2+2*s**6 if B else O,O,O]
    J=response(base)
    D=det(J)
    assert int(D[(0,)*5])
    print('B',B,'Jacobian determinant',D)
    F,T,_=center(*base)
    assert not any(F) and not any(T[1])
    assert T[0]==[0,0 if B else s**26,0]
    def series(direction):
        def check(X,t):
            return center(*pert(base[:4],direction,t),*[x+a for x,a in zip(X,base[4:])],mod=e2)
        p=first(check([O]*4,z)[0])
        alpha=sol(J,[-coeff(f,1)for f in p])
        q=first(check([t*z for t in alpha],D*z)[0])
        assert all(trim(f)==0 for f in q)
        beta=sol(J,[-D*coeff(f,2)for f in q])
        return check([D*x*z+y*z**2 for x,y in zip(alpha,beta)],D**2*z)
    F,T,_=series(2 if B else 3)
    assert not any(F)
    assert all(not coeff(t,1)for t in T[0])
    if B:
        assert all(not (x-2*s*y) for x,y in zip(T[1],T[0]))
    F,T,_=series(1)
    assert not any(F)
    assert all(not coeff(t,1)for t in T[0])
    print('Implicit axes through degree two, B derivative passed')
init()
axes(0)
axes(10)

R=T.get(('c','h','v','z'),13)
c,h,v,z=R.gens()
O=0*c
I=c**0
def pole(f,u,g):
    W=[I,O,O,2*c,2*I,2*f,c*c+2*h,v]
    P={32-j:a for j,a in enumerate(W)}
    P.update({19-j:-u*a for j,a in enumerate(W)})
    P[13]-=g
    return gate(P),W
f=-c*(c*c+h)
assert pole(z,O,O)[0][0][0]==8*(z-f)
u=-pole(f,O,O)[0][0][1]
g=-pole(f,u,O)[0][0][3]
(F,V,L),W=pole(f,u,g)
assert not any(F[i]for i in [0,1,3])
p,q,r=[F[i]for i in [2,4,5]]
print('Degrees', [x.degrees()for x in [p,q,r]])
def proj(x,y):
    a=p.resultant(q,x)
    b=p.resultant(r,x)
    d=q.resultant(r,x)
    candidate=a.resultant(b,y).gcd(b.resultant(d,y))
    print('c degree and factors',candidate.degrees(),[(t.degrees()[0],k)for t,k in candidate.factor()[1]])
    return a,b,d,candidate
def sub(t,C,H,V):
    return t.compose(C,H,V,O)
def check_origin():
    assert [sub(t,O,h,v)for t in [p,q,r]]==[-h**3+5*h+9*v**2,v*(6*h+8*v**2),v*(2*h**3+5*h+v**2)]
    J=det([[x.derivative(i)for i in range(3)]for x in (p,q,r)])
    assert sub(J,O,h,O)%(h*h-5)==4
    assert not sub(u,O,h,O) and not sub(g,O,h,O)
    return J
J=check_origin()
from flint import nmod_poly as N
def nz(t):return N([int(t[i,0,0,0]) for i in range(t.degrees()[0]+1)],13) if t else N([],13)
def finite_fiber():
    a,b,d,raw=proj(1,2)
    X=N([0,1],13)
    survive=N([1],13)
    for f0,k in nz(raw).factor()[1]:
        if f0==X:continue
        def inv(t):return t.pow_mod(13**f0.degree()-2,f0)
        def gcd_polys(*polys):
            def trim(x):
                while x and not x[-1]:x.pop()
                return x
            A=[]
            for B in polys:
                B=trim(B)
                while B:
                    inv_lead=inv(B[-1])
                    while len(A)>=len(B):
                        factor=(A[-1]*inv_lead)%f0
                        offset=len(A)-len(B)
                        for j,z0 in enumerate(B):A[j+offset]=(A[j+offset]-factor*z0)%f0
                        trim(A)
                    A,B=B,A
            assert A
            if len(A)==1:return None
            assert len(A)==2
            return (-A[0]*inv(A[1]))%f0
        def poly(t,y,other=N([],13)):
            out=[N([],13)for _ in range(t.degrees()[y]+1)]
            for (i,j,l,_),coeff in t.to_dict().items():
                exponent,known=(j,l) if y==1 else (l,j)
                out[exponent]+=(int(coeff)*X**i*other**known)%f0
            return [el%f0 for el in out]
        VV=gcd_polys(*[poly(t,2) for t in (a,b,d)])
        if VV is None:continue
        HH=gcd_polys(*[poly(t,1,VV)for t in (p,q,r)])
        if HH is None:continue
        def value(t):
            return sum((z0*HH**j for j,z0 in enumerate(poly(t,1,VV))),N([],13))%f0
        assert all(not value(t) for t in (p,q,r))
        G,U=value(g),value(u)
        D0=U.pow_mod(13**(f0.degree()-1),f0)
        A=sum((value(w)*D0**(7-i) for i,w in enumerate(W)),N([],13))%f0
        if G!=D0.pow_mod(12,f0)*A%f0:continue
        assert not G and U
        D1=7*D0%f0
        D2=28*D0**2%f0
        D3=(378*D0**4-1)*inv(7*D0)%f0
        for i in range(8):
            def cv(i):return [N([1],13),D1,D2,D3][i] if 0<=i<=3 else N([],13)
            y0=sum((cv(k)*(cv(i-k)-D0*cv(i-k-1)) for k in range(4)),N([],13))%f0
            assert y0==value(W[i])
        if f0==X**4+5:assert HH==X**2 and VV==3*X and not value(J)
        else:assert value(J).gcd(f0)==1
        print('survive',f0,'coord',HH,VV,D0,'Jac',value(J))
        survive*=f0
    assert survive==(X**4+5)*(X**8+11*X**4+8)
finite_fiber()

def check_tangent():
    A=c**4+5
    vec=lambda t:sub(t,c+3*z,c*c+c*z,3*c)%A%(z**3)
    def cf(x,k):
        return R.from_dict({(*m[:-1],0):a for m,a in vec(x).to_dict().items()if m[-1]==k})
    assert all(vec(f)%(z*z)==0 for f in [p,q,r])
    minor=(p.derivative(0)*q.derivative(2)-q.derivative(0)*p.derivative(2))
    assert cf(minor,0).gcd(A)==1
    assert [cf(u,1),cf(g,1)]==[9*c*c,I]
    assert all(not cf(f,0) for f in L)
    assert [cf(f,1) for f in L]==[0,0,8*c,10]
    assert all(not cf(row[1],0) and not cf(row[2],0) and not cf(row[2],1)for row in V)
    T0=[[cf(f,k) for k,f in enumerate(row)]for row in V]
    print('tangent quotient and projected rows', [cf(f,1) for f in L], T0)
    assert T0==[[8*c*c,11*c,0],[4*c,10,0],[6*c**3,0,4*c]]
    A0,B0,C0=T0[1]
    D0,E0,F0=T0[2]
    assert ((A0*F0-C0*D0)**2-4*(A0*E0-D0*B0)*(B0*F0-C0*E0))%A==3
def square_lift():
    # z^i*H_i clears the negative powers for the low terms.
    Z=z*z
    D=[I,7*Z,28*Z**2,(378*Z**3-z*z)/7]
    H=[sum(comb(7,i)*(-Z)**i*D[j-i] for i in range(max(0,j-3),min(7,j)+1))for j in range(10)]
    assert [H[j]for j in (0,1,2,4)]==[I,0,0,z**4]
    V0=[I]
    for n in range(1,9):
        V0.append((H[n]-sum(V0[k]*V0[n-k] for k in range(1,n)))/2)
    F9=sum(V0[k]*V0[9-k]for k in range(1,9))-H[9]
    print('square family z^9 F9',F9)
    assert F9==z**6*3*(z**4+11)*(z**8+2)
check_tangent()
square_lift()

print('Independent projection checks passed')
