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
from flint import nmod_mat as M
ctx.threads=1

R=T.get(('a','b','c','e'),13)
a,b,c,e=R.gens()
I,O=a**0,a*0
def LC(m=1):
    M=[I,O,b,c]+[e*a**i for i in range(12)]
    M[13]-=a**13
    h=[I];d=[I]
    for i in range(1,16):
        h.append((M[i]-sum(h[k]*h[i-k]for k in range(1,i)))/2)
        d.append((h[i]-sum(d[k]*d[i-k]for k in range(1,i)))/2)
    return h,d
h,d=LC()
def ev(F):return F.compose(a,b,c,O)

def ps(F):return F.compose(O,b,O,e)
assert ps(h[10])==b*(8*b**4+10*b*b*e+e**2)
assert ps(h[10]).compose(O,I,O,e)==(e-6)*(e-10)
assert ps(h[12])(0,1,0,10)==0
for B,E in [(1,6),(0,1)]:
 fs=[h[9],h[11],d[5],h[13]]
 def at(p):return int(p(0,B,0,E))
 mat=M([[at(f.derivative(j))for j in [0,2]]for f in fs],13)
 H=at(h[12])
 z=M(mat.tolist()[:2],13).inv()*M([[0],[-5*H]],13)
 assert mat[0,0]*mat[1,1]-mat[0,1]*mat[1,0]
 print("B,E",B,E,"H",H,"d6",at(d[6]),"mat",mat,"z",z)
 out=mat*z
 print("shift",out,"B_d5/t",(int(out[2,0])+2*at(d[6]))%13)
 r3=(int(out[3,0])-5*H*at(d[2]))%13
 r2=at(h[14]);print("r3,r2",r3,r2)

# b=1 tests
for v0 in [0,7]:
    P2=-6*2
    P3=-6*(8+8*2)
    M3=-6*v0
    e6=(P3+M3-P2)*pow(16,-1,13)%13
    e3=(P2-P3+M3)*pow(4,-1,13)%13
    e5=(7*(P3-M3)-e3)*pow(10,-1,13)%13
    print("b=1, shift",v0,[e6,e5,e3])
    if v0==0:assert [e6,e5,e3]==[8,9,7] and (e3+6*e5)%13
    else:assert [e6,e5,e3]==[7,5,3] and (2*e6-e5)%13
# b=0, last minimal case
def sub(f):return f.compose(a*e**3,b*e**2,7*e,I)

# c denotes negative cubic C/t; b and a local positive variations, e=t
H=[sub(f) for f in h]
D=[sub(f) for f in d]
# leading full quotient at t^12:
def rhs(X):
    return 6*X**4+3*X**2+4*X-5
def coef(x,u,i):
    j=R.gens().index(u)
    return R.from_dict({m[:j]+(0,)+m[j+1:]:v for m,v in x.to_dict().items()if m[j]==i})
X=c
L=rhs(X)
def jet(H,D,T,s):
    # leading G coefs at t12, local u^4..7
    U=(X+1)*s
    Y=U**2-1
    Z=((X+2)**16*sum(-2*coef(H[i],e,12-i)*X**(16-i)for i in range(9,13))if s==1 else -6*X**7)
    W=Y**4*rhs(U)-Z
    return [coef(W,X,i)for i in range(4,8)]
print("G",jet(H,D,e,1),jet(H,D,e,-1))

def spec(f):return f.compose(-2*I,I,c,e)
H=[spec(f) for f in H];D=[spec(f)for f in D]
R2=T.get(('x','c'),13)
x,z=R2.gens()
def at(f,n):return coef(f,e,n)(0,0,0,0)*x**0 if n>=0 else x*0
HH=[at(H[i],16-i)for i in range(16)];DD=[at(D[i],8-i)for i in range(9)]
print("coeffs H",HH,"D",DD)
O2=x*0
# transfer local h,d to rational reductions
aa=[at(H[i],4-i)if i<=4 else O2 for i in range(8)]
cc=[at(D[i],4-i)for i in range(5)]
tt=[at(H[i],12-i) for i in range(13)]
print('a,c,t',aa,cc,tt)
# positive T coefficients of t16 at u^0..3. Need H16.
H16=-sum(H[i]*H[16-i]for i in range(1,16))/2
TT=-2*sum(((HH[i] if i<16 else at(H16,0))+sum(aa[j]*tt[i-j]for j in range(1,5) if 9<=i-j<=12))*x**(16-i)for i in range(13,17))
BB=sum(cc[j]*x**(4-j)for j in range(1,5))
Z=(x+2)**16*TT-rhs(x+1)*BB*(x+2)**4
Z=Z%(x**4)
print("TT",TT,"BB",BB,"Z",Z)
# R' polynomial with - side triple and + moments Z
def deriv(p):return p.derivative(0)
p=deriv(Z)
r=(p*(1-3*x/2+6*x*x/4)/8)%(x**3)
R0=(x+1)**3*r.compose(x-1,z)
def cf(f,i):return R2.from_dict({(0,j):v for (k,j),v in f.to_dict().items()if k==i})
E=[cf(R0,i-1)/i for i in (6,5,3)]
Y=x*x-1
def jcol(s,i):
    return (-2*(Y**8//(s*x-1)**i))%(Y**4)
J=sum(jcol(1,i)*DD[i]for i in range(5,9))+6*z*z*jcol(-1,6)
J-=jcol(-1,5)*cf(J,7)/cf(jcol(-1,5),7)
J=[cf(J,i)for i in [6,5,3]]
Q=[cf(rhs(x)**2 % (Y**4),i)for i in [6,5,3]]
print("J,E,Q",J,E,Q)
def det(J,E,Q):
 return sum(J[i]*(E[i-2]*Q[i-1]-E[i-1]*Q[i-2])for i in [0,1,2])
def cross(J,E):return J[0]*E[1]-J[1]*E[0]
D0=det(J,E,Q)
R0=cross(J,Q)**2-4*cross(J,E)*cross(E,Q)
print(D0,R0,D0.gcd(R0).gcd(z**3-3))

assert jet(H,D,e,-1)==[O]*4
assert D0==4*z*z+3 and D0.gcd(z**3-3)==x**0
k0=6+9*z*z
def jdirect(p,q,r,s):
    w=p*jcol(1,5)+q*jcol(-1,5)+r*jcol(1,6)+s*jcol(-1,6)
    assert not cf(w,7)
    return [cf(w,i) for i in [6,5,3]]
J0=jdirect(0,-6,0,3)
assert J0==[8*x**0,10*x**0,6*x**0]
assert jdirect(1,8,10,0)==[O2,10*x**0,6*x**0]
Q0=[4*k0,8*k0,16-16*k0]
E0=[z*z,-9*z*z,-9*z*z]
assert det(J0,E0,Q0)==8*z*z*(z*z-3)
for u in (5,-5):
 R1=cross(J0,Q0)**2-4*u*u*cross(J0,E0)*cross(E0,Q0)
 assert R1%(z*z-3)==5*x**0
 print('res',R1%(z*z-3))
print("boundary 5th scale",J0,E0,Q0,det(J0,E0,Q0))

# Check final low jets by direct expansion of the physical model
def raw():
    M=T.get(('z','x','t'),13)
    z0,x0,t=M.gens()
    def tr(p):return p%(t**17)%(z0**3-3)
    def cf(p,i):
        return M.from_dict({(j,0,k):v for (j,r,k),v in p.to_dict().items() if r==i})
    def read(p,i):
        return R2.from_dict({(k,j):v for (j,k,r),v in p.to_dict().items() if r==i})
    def root(p,n):
        s=x0**n
        for j in range(n-1,-1,-1):s+=cf(tr(p-s*s),j+n)*x0**j/2
        return tr(s)
    N=(12+2*(7-6*z0*z0)+6*6*pow(4,-1,13)+6*pow(2,-1,13))
    b2=-N*z0*z0/3
    W=[t**0,0,t*t,7*t,t**0]+[(-2*t**3)**i for i in range(1,13)]
    X=tr(sum(f*t**j*(x0-1)**(16-j) for j,f in enumerate(W)))
    Y=tr((-x0-1)**16+b2*t**4*(-x0-1)**14+z0*t**4*(-x0-1)**13)
    p=tr(X*Y)
    S=root(p,16)
    B=root(S,8)
    j=read(tr(B*B-S),8)
    g=tr(S*S-p-t**12*rhs(x0)*B)
    v=read(g,16)
    assert cfpoly(j,7)==0 and [cfpoly(j,i)for i in (6,5,3)]==J
    plus=v.compose(x+1,z)%(x**4)
    minus=v.compose(-x-1,z)%(x**4)
    assert deriv(plus)==deriv(Z) and not deriv(minus)
    print("direct check at r^3~t",j,plus,minus)
cfpoly=cf
raw()
