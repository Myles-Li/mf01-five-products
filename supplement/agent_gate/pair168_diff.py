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

R=T.get(('b','c','u','v','d'),13)
b,c,u,v,z=R.gens()
I,O=b**0,b*0
F=b**4+b**3+b**2+b+1
def red(f):return f%F
def hats(s):
    M=[I,O,b,c,O,u,O,v,O,O,O,O,O,-z,O,-b*z,O]if s else [I,O,I,9*I]+[O]*13
    h=[I];d=[I]
    for i in range(1,17):
        h.append(red((M[i]-sum(h[j]*h[i-j] for j in range(1,i)if i%2 or j%2==0))/2))
        d.append(red((h[i]-sum(d[j]*d[i-j] for j in range(1,i)if i%2 or j%2==0))/2))
    return h,d
H,D=hats(True);h,d=hats(False)
def rsum(H,D):return red(H[13]+D[2]*H[11]+D[3]*H[10]+D[4]*H[9]+6*(H[14]+D[2]*H[12]+D[4]*H[10]))
eq=[H[9]+1,D[5]-4+2*(D[6]-3),H[11]-9+5*(H[12]-7),rsum(H,D)-rsum(h,d)]
def inv(f):
    u,v=f,F;x,y=I,O
    while v:
        q=u//v
        u,v=v,u-q*v
        x,y=y,x-q*y
    assert u.is_constant() and u
    return x/u(0,0,0,0,0)
def solve(eq):
    A=[[f.derivative(i)for i in range(1,5)]+[-f.compose(b,O,O,O,O)]for f in eq]
    for k in range(4):
        v=inv(A[k][k])
        A[k]=[red(x*v)for x in A[k]]
        for i in range(4):
            if i!=k:A[i]=[red(x-A[i][k]*y)for x,y in zip(A[i],A[k])]
    a=[x[4]for x in A]
    assert not any(red(f.compose(b,*a))for f in eq)
    return a
sol=solve(eq)
print('W odd parameters',sol)
assert all(inv(f) for f in sol[2:])
H,D=[[red(x.compose(b,*sol))for x in V] for V in [H,D]]

t=c
k=u
U=v
def trunc(f):return f%(t**17)%F
def val(f,n):return (f//t**n).compose(b,O,k,U,z) % F
def cf(f,i):return R.from_dict({(m[0],m[1],m[2],0,m[4]):x for m,x in f.to_dict().items()if m[3]==i})%F
def mul(*f):
    out=I
    for x in f:out=trunc(out*x)
    return out
def tr(f):return trunc(f)%(U**8)
def zsum(X,n,u):
    return tr(sum(f*u**(n-i) for i,f in enumerate(X[:n+1])))
# Local exact through retained weights
N=[I,O,I,9*t+k*t**3]+[O]*13
A=[I];B=[I]
for i in range(1,17):
    A.append(trunc((N[i]-sum(A[j]*A[i-j]for j in range(1,i)))/2))
    B.append(trunc((A[i]-sum(B[j]*B[i-j]for j in range(1,i)))/2))
AS=[[f*t**(i+i%2)for i,f in enumerate(H)],[f*t**i for i,f in enumerate(A)]]
CS=[[f*t**(i+i%2)for i,f in enumerate(D)],[f*t**i for i,f in enumerate(B)]]
def direct(E,m,U):
    return sum(E[k-1]*sum(comb(m,i+k)*2**(m-k-i)*U**i for i in range(m-k+1)) for k in [1,2])
def deltaS(s):
    return t**10*(direct([-1,8],8,U)+direct([-1,8],8,-2-U))
def deltaB(s):
    z,q=(D,d) if s==0 else (d,D)
    return t**6*(direct(z[5:7],4,U)+direct(q[5:7],4,-2-U))
def jets(s):
    f=zsum(AS[s],8,U);g=zsum(AS[1-s],8,-2-U)
    c=zsum(CS[s],4,U);d0=zsum(CS[1-s],4,-2-U)
    B=tr(mul(c,d0)+deltaB(s))
    S=tr(mul(f,g)+deltaS(s))
    T=tr(-2*sum(AS[s][i]*AS[s][j]*U**(16-i-j) for i in range(9,17)for j in range(17-i)))
    G=tr(mul(T,g,g)+2*mul(f,g,deltaS(s)))
    J=tr(mul(B,B)-S)
    return G,B,J
g1,b1,j1=jets(0)
g2,b2,j2=jets(1)
def func(P,N):return trunc((cf(N,3)-cf(N,2)+(cf(P,1)+cf(N,1))/4)/2)
J=func(j1,j2)
print("J",[(i,val(J,i))for i in [6,8]])

def tau(H,D):return red(H[12]+8*D[2])
def m(H,D):return red(-2*(H[11]-D[2]+6*tau(H,D)))
def r2(H,D):return red(H[14]+D[2]*H[12]+D[4]*H[10])
lp=I*9
l2=red((m(H,D)+m(h,d))/4)
l1=red(tau(h,d)-tau(H,D))
l0=red(-2*tau(h,d)-l2+l1)
print('llevels',l2,l1,l0)
def W(s,L,z=O,v=O):
    x=(1+U)*s;Y=x*x-1
    return tr(t**10*(lp+L*t*t)*Y**2+t**12*(l2*x*x+l1*x+l0)+t**14*(z+v*U))
def solvevar(f,q):
    return red(-f.compose(b,O,O,O,O)*inv(f.derivative(q)))
guess=tr(g2-b2*W(-1,z))
eq6=val(cf(guess,6),12)
eq7=val(cf(guess,7),12)
print("L,k",eq6,eq7)
LL=red(-eq6.compose(b,O,k,O,O)*inv(eq6.derivative(4)))
kk=solvevar(red(eq7.compose(b,O,k,O,LL)),2)
LL=red(LL.compose(b,O,kk,O,O))
print("sol",LL,kk)
def repl(f):return trunc(f.compose(b,t,kk,U,O))
g2,b2,j2=map(repl,[g2,b2,j2])
E5=red(-4*(r2(H,D)-r2(h,d)))
E3=red(-2*E5)
E6=red(7*E5)
E4=red(-4*(r2(H,D)+r2(h,d))-3*E6)
print("E",E6,E5,E4,E3)
x=-1-U
E6local=tr(E6*x**6+E5*x**5+E4*x**4+E3*x**3)
test=tr(g2-b2*W(-1,LL,k,z)-t**14*E6local)
eq4=val(cf(test,4),14)
eq5=val(cf(test,5),14)
print("eq45",eq4,eq5)
z0=solvevar(eq4,2)
z1=solvevar(red(eq5.compose(b,O,z0,O,z)),4)
print('z0,1',z0,z1)
R1=tr(g1-b1*W(1,LL))
R2=tr(g2-b2*W(-1,LL,z0,z1))
E=func(R1,R2)
print('E jets',val(E,14),val(E,16))
L1=tr(W(1,LL))
L2=tr(W(-1,LL,z0,z1))
# Q can be computed with the full quotient, as the difference is killed by the projection.
Q=func(tr((L1//t**10)**2-(lp+LL*t*t)**2*b1),tr((L2//t**10)**2-(lp+LL*t*t)**2*b2))
print("Q jets",val(Q,2),val(Q,4))

A1=red(D[6]-3)
A2=E5
A3=red(8*(H[12]+4*D[2]-8))
B1=val(repl(J),8)
B2=val(E,16)
B3=val(Q,4)
R0=red((A1*B3-A3*B1)**2-4*(A1*B2-A2*B1)*(A2*B3-A3*B2))
print('J,E,Q',A1,A2,A3,B1,B2,B3)
print('res',R0,R0.gcd(F))
assert R0==12*b**3+11*b**2+8*b+7 and R0.gcd(F)==I
assert [B1,B2,B3]==[3*b**3+11*b**2+10*b+5,b**3+7*b**2+2*b+3,3*b**3+9*b**2+3]
assert not val(repl(J),6) and not val(E,14) and not val(Q,2)

# Exact cancellation of the three lower layers, over Q.
from fractions import Fraction as QQ
def bino(q,k):
    v=QQ(1)
    for j in range(k):v*=(q-j)/(j+1)
    return v
def rr(q,i):
    return bino(q,i//2)if i%2==0 else QQ(7,8)*q*bino(q-1,(i-3)//2)
def hh(i):return rr(QQ(1,2),i)
def dd(i):return rr(QQ(1,4),i)
assert hh(9)==-5*hh(10)
assert dd(5)+3*dd(6)==0
M=-2**13*(hh(11)+dd(2)*hh(9)+6*(hh(12)+dd(2)*hh(10)))
K=-2048*hh(10)
assert M-2*K*dd(2)==0
R3=hh(13)+dd(2)*hh(11)+dd(3)*hh(10)+dd(4)*hh(9)
R2=hh(14)+dd(2)*hh(12)+dd(4)*hh(10)
assert R3+7*R2==0
print('rational cancellations checked',dd(5),M,K,R3,R2)
# Independent physical model. Reconstruct both roots directly from the original degree 32 input.
from math import comb
def trphys(q):
    return (q % (t**17)) % F
def physical(sign):
    if sign==1:
        c0,u0,v0,z0=sol
        W= [I,O,b,c0*t,O,u0*t,O,v0*t,O,O,O,O,O,-z0*t,O,-b*z0*t,O]
    else:
        W= [I,O,I,9*t+kk*t**3]+[O]*13
    return trphys(sum(f*t**i*(sign*U-1)**(16-i)for i,f in enumerate(W)))
def term(P,i):
    return R.from_dict({(m[0],m[1],0,0,0):v for m,v in P.to_dict().items() if m[3]==i})
def sqfloor(P,n):
    out=U**n
    for k in range(1,n+1):
        out+=term(trphys(P-out**2),2*n-k)*U**(n-k)/2
    return trphys(out)
P0=trphys(physical(1)*physical(-1))
S0=sqfloor(P0,16)
B0=sqfloor(S0,8)
J0=trphys(B0**2-S0)
G0=trphys(S0**2-P0)
# W+ expansion globally at X=U. W- differs at t^14 in its value and derivative.
L0=trphys(t**10*(lp+LL*t*t)*(U**2-1)**2+t**12*(l2*U**2+l1*U+l0)+t**14*(z0+z1*(-U-1)))
P1=trphys(G0-L0*B0)
P2=trphys((L0//t**10)**2-(lp+LL*t*t)**2*B0)
def local(Y,s):
    return trphys(Y.compose(b,t,O,s*(U+1),O))
def read(Y,n):return val(func(local(Y,1),local(Y,-1)),n)
assert val(cf(local(P1,-1),6),12)==O and val(cf(local(P1,-1),7),12)==O
for j in (4,5):assert val(cf(local(P1,-1),j),14)==cf(E6local,j)
assert read(J0,8)==B1 and read(P1,16)==B2 and read(P2,4)==B3
print("direct degree 32 reconstruction confirmed")

# Coefficients of W_i=q0 a^i + q2 b a^(i-2) + q3 c a^(i-3)+q4 e a^(i-4)
def response(i,j):
    return sum(comb(11+k-j,k-j)*comb(12,i-k)*(-1)**(i-k)for k in range(j,5))
coeffs={}
for i in range(5,17):
    coeffs[i]=[response(i,j)for j in (0,2,3,4)]
    if i<=11:
        assert all(not x%13 for x in coeffs[i][:3])
print('W5,W7',coeffs[5],coeffs[7])
assert coeffs[5]==[-4368,-364,-78,-12]
assert coeffs[7]==[-171600,-12012,-2145,-220]
assert (QQ(-12012,13)+QQ(220*364,12*13)).numerator%13
assert [s%13 for s in coeffs[13][:3]]==[12,0,0] and [s%13 for s in coeffs[15][:3]]==[0,12,0]

assert pow(2,16,13)==3
# Derivative constraints of the remainder, prior to choosing its constant and degree 1 coefficients.
# For j=2,3 we may read these locally without the O(t^14) unknown coefficients of the quotient.
for s in [1,-1]:
    X=s*(1+U)
    Et=tr(E6*X**6+E5*X**5+E4*X**4+E3*X**3+(-3*E6-2*E4)*X**2)
    for i in (2,3):
        v=val(cf(local(P1,s),i),14)
        print('P1',s,i,v,'Et',cf(Et,i))
        assert v==cf(Et,i)
print('reconstructed remainder derivatives agree')
