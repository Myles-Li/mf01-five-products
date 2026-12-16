"""Second certificate, constructed with 5 explicit products of Taylor series.
Needs python-flint. Does not import the rational verifier or the search.
"""
from pathlib import Path
from flint import arb, arb_mat, arb_poly, ctx
ctx.prec=512
ctx.threads=1
if not __debug__:
    raise RuntimeError("Enable assertions")

def parameters():
    y=[arb(s) for s in Path(__file__).with_name("centre156.txt").read_text().split()]
    c=y[7]/2
    p=(y[6]-c*c)/2
    q=(y[5]-2*p*c)/2
    b4=y[4]-p*p-2*c*q+1
    z=(2*p*q+b4*c-y[3])/2
    b2=y[2]-q*q+z*z
    return [s.mid() for s in [c,p,q,z,b4,b2,y[1],y[0],*y[8:]]]

class Jet:
    def __init__(self,val,grad=None):
        self.v=arb_poly(val)
        self.d=grad if grad is not None else [arb_poly([]) for _ in range(23)]
    def __add__(self,b):
        return Jet(self.v+b.v,[a+c for a,c in zip(self.d,b.d)])
    def __sub__(self,b):
        return Jet(self.v-b.v,[a-c for a,c in zip(self.d,b.d)])
    def __mul__(self,b):
        return Jet(self.v*b.v,[a*b.v+c*self.v for a,c in zip(self.d,b.d)])

def evaluate(y,a0):
    X=Jet([a0,1])
    pars=[Jet([t],[arb_poly([int(i==j)]) for j in range(23)]) for i,t in enumerate(y)]
    c,p,q,z,b4,b2,b1,b0,r,l,m,a,b,h,d,k,t,j,n,v,e,f,g=pars
    X2=X*X                                           # product 1
    C=X2*(X2+c*X)                                    # product 2
    L=C+p*X2+q*X
    N=X2+z*X
    B=(L+N)*(L-N)+b4*C+b2*X2+b1*X+b0               # product 3
    U=r*C+l*X2+m*X
    S=(B+U)*(B-U)+r*r*B+a*C+b*X2+h*X+d             # product 4
    V=k*B+t*C+j*X2+n*X
    P=(S+V)*(S-V)+k*k*S+v*B+e*C+f*X2+g*X           # product 5
    return P

def data(y):
    A=evaluate(y,-1); B=evaluate(y,1)
    pairs=[(A,j) for j in range(1,12)]+[(B,j) for j in range(1,13)]
    F=arb_mat([[p.v[j]] for p,j in pairs])
    J=arb_mat([[q[j] for q in p.d] for p,j in pairs])
    return F,J,(A.v[12],B.v[13],B.v[0]-A.v[0])

def audit():
    x=parameters()
    radius=arb(2)**(-160)
    X=[v+arb(0,radius) for v in x]
    f,J,_=data(x)
    R=J.inv().mid()
    _,A,lead=data(X)
    assert lead[0]>139970 and lead[1]>88555 and lead[2]>633
    V=R*f
    D=R*A
    for i in range(23):
        error=sum(abs(int(i==j)-D[i,j]) for j in range(23))
        assert abs(V[i,0])/radius+error<arb("0.01")
    print("PASS independent 5-gate interval contraction. Taylor coefficients, gap:")
    for y in lead:
        print(y.str(20))
if __name__=="__main__":audit()
