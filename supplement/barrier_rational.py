"""Rational verification of the 13/13 barrier; no ball arithmetic library needed.
A priori bounds are stated in BARRIER.md. Input polynomials in hard_family.py.
"""
from fractions import Fraction
from math import comb
from flint import fmpq, fmpq_mat
from hard_family import high

if not __debug__:
    raise RuntimeError("Enable assertions")
xs=['0.325847245097460814803168008890373',
    '-0.0267154619710744578066343327707875',
    '-0.0234410974565410400146665890405551',
    '0.0353166291230189013228593816602170',
    '0.0000796743055051203399234729444555538',
    '1.43238774890940240360946083252993','0.1']
point=[fmpq(str(Fraction(y))) for y in xs]
r=fmpq(1,10**22)
eps=fmpq(1,2**130)

def analytic_test():
    R,P,F=high()
    J=fmpq_mat([[f.derivative(i)(*point) for i in range(6)] for f in F])
    M=J.inv()
    assert max(sum(abs(t) for t in row) for row in M.tolist())<500
    assert max(abs(y) for y in (M*fmpq_mat([[f(*point)] for f in F])).entries())<fmpq(1,10**31)
    assert all(abs(x)+r<2 for x in point)
    for f in F:
        # Bounds both the l1 gradient and the sum of absolute Hessian entries.
        assert sum(abs(c)*2**sum(k)*sum(k)**2 for k,c in f.to_dict().items())<5*10**11
    assert 500*5*10**11*r<fmpq(1,1000)
    assert fmpq(1,10**31)+500*5*10**11*eps<r/100
    print("PASS exact Jacobian and contraction inequalities")

class Box:
    # An exact rational centre with a rigorous rational absolute error.
    def __init__(self,c,e=0):
        self.c=fmpq(c)
        self.e=fmpq(e)
    def __add__(self,b):
        if not isinstance(b,Box):b=Box(b)
        return Box(self.c+b.c,self.e+b.e)
    __radd__=__add__
    def __neg__(self):
        return Box(-self.c,self.e)
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return (-self)+b
    def __mul__(self,b):
        if not isinstance(b,Box):b=Box(b)
        return Box(self.c*b.c,abs(self.c)*b.e+abs(b.c)*self.e+self.e*b.e)
    __rmul__=__mul__
    def __truediv__(self,n):
        return self*fmpq(1,n)
    def inside(self,lo,hi):
        return self.c-self.e>lo and self.c+self.e<hi

def gate_test():
    a,b,c,d,e,f,g=[Box(v,r if i<6 else eps) for i,v in enumerate(point)]
    assert (26*(f+c)+25*g).inside(30,50)
    assert (26*(f-c)+25*g).inside(30,50)
    # In descending order, independently recover roots from 2 A S' = A' S.
    def coef(n,i):return (-1)**i*comb(n,i) if 0<=i<=n else 0
    p=[]
    for k in range(16):
        p.append(coef(16,k)+a*coef(15,k-1)+b*coef(14,k-2)+c*coef(13,k-3))
        p.append(d*coef(15,k)+e*coef(14,k-1)+f*coef(13,k-2)+g*coef(12,k-3)*25/(31-2*k))
    def sqrtpart(h,n):
        s=[Box(1)]
        for k in range(1,n+1):
            s.append(sum((3*j-2*k)*h[j]*s[k-j] for j in range(1,k+1))/(2*k))
        return s
    def coeff(A,B,k):
        return sum(A[j]*B[k-j] for j in range(len(A)) if 0<=k-j<len(B))
    S=sqrtpart(p,16)
    B=sqrtpart(S,8)
    J=[coeff(B,B,k)-S[k] for k in range(8,17)]
    G=[coeff(S,S,k)-p[k] for k in range(20,30)]
    L=[]
    for i in range(4):
        L.append(G[i]-sum(L[j]*B[i-j] for j in range(i)))
    assert L[0].inside(fmpq(32,100),fmpq(34,100))
    # E and LL track degrees 8 to 3.
    E=[G[k]-coeff(B,L,k) for k in range(4,10)]
    LL=[coeff(L,L,k) for k in range(6)]
    C=B[1]/2
    def proj(h):
        u=[h[k]-B[k]*h[0] for k in range(6)]
        return (u[2],u[3],u[5]-C*u[4])
    (a,b,c),(d,e,f),(g,h,i)=map(proj,[J,E,LL])
    det=a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
    assert det.inside(fmpq(4,100),fmpq(5,100))
    # Independent fourth-gate obstruction.
    Y0,Y1=J[2],B[2]-C*C
    Z0,Z1=J[3]-C*Y0,B[3]-C*Y1
    k0=2*Y0*Z0-C*Y0*Y0
    k1=2*(Y0*Z1+Y1*Z0)-2*C*Y0*Y1-4*(J[5]-C*J[4]+C*C*Z0)
    k2=2*Y1*Z1-C*Y1*Y1-4*(B[5]-C*B[4]+C*C*Z1)
    disc=k1*k1-4*k2*k0
    assert J[2].inside(fmpq(3,10),fmpq(4,10))
    assert disc.inside(fmpq(-31,100),fmpq(-28,100))
    print("PASS exact L4, determinant, J6 and negative discriminant inequalities")
    for name,w in zip(("J6","k0","k1","k2","disc"),(J[2],k0,k1,k2,disc)):
        print(name, float(w.c),float(w.e))

if __name__=="__main__":
    analytic_test()
    gate_test()
