"""(12,14), finite endpoints, g small, D=x(x-r)^2 at the 14 end. Exact F13 jets."""
from square168 import *
from itertools import permutations
def common(V):
    v=V[0]
    for z in V[1:]:v=v.gcd(z)
    return v
def first():
    h=[I,I];u=b
    d=[I]
    for i in range(1,16):
        if i>=2:h.append(((u+1 if i==2 else 0)-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        d.append((h[i]-sum(d[k]*d[i-k]for k in range(1,i)))/2)
    assert d[5]==5*(u+3)*(u+4) and d[6]==3*(u-1)*(u*u+7*u+2)
    assert d[5].gcd(d[6])==I
    assert [int(x(0,-1))for x in h[13:]]==[12,12,7]
    assert [int(x(0,-1))for x in d[5:8]]==[4,11,7]
    r=a
    D=[I,-2*r,r*r]
    Z=[I*(-1)**j*comb(6,j)for j in range(7)]
    S=mult(Z,D)+[O]*8
    f9,J,B,gate=Sgate(S)
    assert not f9 and not any(J)
    A=[comb(5+i,i)*I for i in range(7)]
    H=[O]*6+[I]
    C=([O]*3+mult(Z,mult(D,D))[::-1])[:7]
    cols=[mult(Z,x[::-1])for x in [A,H,C]]
    X,Y=zip(*(gate(x,True)for x in cols))
    assert X[0].gcd(Y[0])==I
    V=minors(X,Y)
    assert common(V)==r-6
    V=[f//(r-6) for f in V]
    L,E,Q=gate([dot(V,w)for w in zip(*cols)])
    J5=[I,-3*I,-1-B[1]*3/2]
    J6=[O,I,3+B[1]*3/2]
    Z=r*r+8*r+5
    P=dot(E,minors(J5,J6))
    assert common(L)==r**2 and common(E)==(r-1)*r**3
    assert common(minors(E,Q))==(r-5)**2*(r-1)**2*r**7
    assert common(minors(E,J5))==(r-1)*Z*(r-2)**2*r**3
    assert P==5*(r+2)*(r-1)*Z*(r-2)**2*r**3
    for f in [V[1],V[2]]:
        assert f.gcd((r-5)*(r-2)*Z*(r+2))==I
    print("r != 6 checked. Large-root plane =",P.factor())
    assert [int(x(6,0)) for x in X+Y]==[12,1,6,11,2,12]
    K=[a,a-6*b,b]
    B[:]=[x(6,0)*I for x in B]
    L,E,Q=gate([dot(K,[x(6,0)*I for x in row])for row in zip(*cols)])
    J5,J6=[[x(6,0)*I for x in w]for w in [J5,J6]]
    assert common(L)==common(E)==I
    assert dot(E,minors(J5,J6))==a
    assert common(minors(E,Q))==a+2*b
    print("r = 6 checked. L, E, Q =", L,E,Q)
if __name__=="__main__":
    tails()
    first()

def det(M):
    return sum((-1)**sum(x>y for j,y in enumerate(p)for x in p[:j])*prod([row[i] for row,i in zip(M,p)])for p in permutations(range(len(M))))
def prod(X):
    x=I
    for f in X:x=tr(x*f)
    return x
def tr(x):return x % (t**3)
def trz(V):return [tr(x)for x in V]
r,t=a,b
# ascending x coeffs
def mul(*V):
    a=[I]
    for v in V:a=trz(mult(a,v))
    return a
def rem(V,A):
    V=V[:]
    assert A[-1]==I
    for i in reversed(range(len(V)-len(A)+1)):
        for j in reversed(range(len(A)-1)):V[i+j]=tr(V[i+j]-V[i+len(A)-1]*A[j])
    return (V+[O]*len(A))[:len(A)-1]
def ep(m):return [I*(-1)**(m-i)*comb(m,i) for i in range(m+1)]
A=[O]*6 + [6*t*t,t,I]
A4=[O]*2 + [11*t*t,7*t,I]
W=ep(6);w=ep(3)
D=[r*r,-2*r,I];d=[-r,I]
f9,_,B,gate=Sgate(mul(A,W,D)[::-1])
assert not tr(f9) and trz(B)==mul(A4,w,d)[::-1]
# g column
C0=rem([comb(5+i,i)*I for i in range(10)],A)
assert not any(rem([z-(i==0)*I for i,z in enumerate(mul(C0,W))],A))
# h9,h10,h13 columns, shifted x^-7
def col(V):
    tail=mul(D,W,V)[:7]
    raw=mul(A,D,tail)
    # For i=15, at most x^-1*t^4, vanishes
    assert not any(raw[:7])
    return rem([(-2*x)for x in raw[7:]],A)
C9=col([O]*6+[I])
C10=col([O]*3+[4*t*t/11,7*t/11,I])
C13=col([6*t*t,t,I])
cols=[C0,C9,C10,C13]
cs=[mul(h[:7],W)[::-1] for h in cols]
M=[[h[7]for h in cols]]+[list(z)for z in zip(*(gate(c,True)for c in cs))]
v0=[(-1)**i*det([w[:i]+w[i+1:]for w in M])for i in range(4)]
g=trz([dot(v0,h)for h in zip(*cs)])
L,E,Q=[trz(z)for z in gate(g)]
# negative x=0 tail times (x-r), eliminate simple pole
H=mul(w,d,[7*t*t,11*t,4*I])[:3]
neg=mul(H,d)
neg[3]-=H[2]
assert not neg[3]
Jraw=mul(A4,w,neg)
assert not any(Jraw[:3])
J=[Jraw[9],Jraw[8],tr(Jraw[6]-Jraw[7]*B[1]/2)]
U=trz(minors(J,E))
F=trz(minors(E,Q))

def cv(f,i):return sum((c*I*r**e[0]for e,c in f.to_dict().items()if e[1]==i),O)
def shift(f,v):return sum((c*I*r**k*t**e[1]*comb(e[0],k)*v**(e[0]-k) for e,c in f.to_dict().items()for k in range(min(2-e[1],e[0])+1)),O)

def tests():
    U2=[shift(f,2)for f in U]
    assert U2==[5*r*r+7*r*t+12*t*t+3*t,6*r*r+r*t+9*t*t+t,11*r*r+7*r*t+t*t+6*t]
    Z=r*r+8*r+5
    K=[[cv(f,0).derivative(0)%Z,cv(f,1)%Z]for f in U]
    assert K==[[7*I,4*r],[6*r+7,4*r+2],[3*r+3,6*r+9]]
    assert common([x%Z for x in minors(*zip(*K))])==I
    F5=[shift(f,5)for f in F]
    assert F5==[5*r*r+8*r*t+11*t*t,7*r*r+6*r*t+5*t*t,7*r*r+6*r*t+2*t*t]
    assert common(F5)==I
    print("r = 2",U2,"quadratic roots",K,"r = 5",F5)
    assert shift(v0[0],6)==9*r*r+9*r*t+r+2*t*t+t
    assert shift(v0[3],6)==3*r*r+6*r*t+3*r+2*t*t+3*t
def six(h):
    def co(f):
        return sum((c*I*(-1+h*t)**e[0]*t**sum(e)for e,c in shift(f,6).to_dict().items()),O)%(t**3)
    subs=lambda Z:[co(f) for f in Z]
    qM=[subs(z) for z in M]
    # Solve for H9,H10 with H13=1. The determinant has unit constant coefficient.
    g0= -2*r*t if h==0 else 4-2*r*t if h==1 else 4-2*(5*t+r*t*t)
    v=[g0,O,O,I]
    lo=[-dot(m,v) for m in qM[:2]]
    p,q=qM[0][1:3]
    s,u=qM[1][1:3]
    den=p*u-q*s
    c=den(0,0)
    inv=tr((1-(den/c-1)+(den/c-1)**2)/c)
    v[1]=tr((lo[0]*u-lo[1]*q)*inv)
    v[2]=tr((p*lo[1]-s*lo[0])*inv)
    assert all(not tr(dot(m,v))for m in qM[:2])
    G=[tr(dot(v,subs(row)))for row in zip(*cs)]
    old=B[:]
    B[:]=subs(B)
    L,E,Q=[trz(z)for z in gate(G)]
    B[:]=old
    if h==0:
        V=[f%(t*t) for f in minors(subs(J),E)]
        assert V==[5*t,2*r*t+12*t,r*t+3*t]
    elif h==1:
        V=[f%(t*t) for f in minors(Q,E)]
        assert V==[r*t+8*t,11*r*t+10*t,4*r*t+6*t]
    else:
        assert not tr(dot(qM[2],v))
        V=trz(minors(Q,E))
        assert V==[(r+3)*t*t,(11*r+4)*t*t,(4*r+4)*t*t]
    print("r = 6 test",h, V)
if __name__=="__main__":
    tests()
    for h in [0,1,10]:six(h)
