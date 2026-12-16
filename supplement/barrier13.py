"""Validate a real 13/13 witness for the six high conditions, and rule out gate 5.
All inequalities certified by Arb balls. Requires python-flint 0.9.0.
"""
from flint import arb,arb_mat,ctx
from math import comb
ctx.prec=200
ctx.threads=1
if not __debug__:
    raise RuntimeError("Enable assertions")

class Jet:
    def __init__(self,val,d):
        self.x=arb(val)
        self.d=d
    def __add__(self,o):
        if isinstance(o,Jet):return Jet(self.x+o.x,[a+b for a,b in zip(self.d,o.d)])
        return Jet(self.x+o,self.d)
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.x,[-a for a in self.d])
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return (-self)+o
    def __mul__(self,o):
        if isinstance(o,Jet):
            return Jet(self.x*o.x,[a*o.x+b*self.x for a,b in zip(self.d,o.d)])
        return Jet(self.x*o,[a*o for a in self.d])
    __rmul__=__mul__
    def __truediv__(self,o):
        return self*(arb(1)/o)

def series(X,g):
    a,b,c,d,e,f=[Jet(x,[arb(int(i==j)) for j in range(6)]) for i,x in enumerate(X)]
    # Ascending powers of the original x. H'=25*(x^2-1)^12, H(0)=0.
    p=[Jet(0,[arb(0)]*6) for _ in range(33)]
    for m,offset,fac in ((16,0,1),(15,0,a),(14,0,b),(13,0,c),
                         (15,1,d),(14,1,e),(13,1,f),(12,1,25*g)):
        for j in range(m+1):
            w=fac*((-1)**(m-j)*comb(m,j))
            if m==12:w=w/(2*j+1)
            p[2*j+offset]+=w
    def sqroot(h,n):
        s=[0]*(n+1)
        s[n]=h[2*n]
        for i in reversed(range(n)):
            s[i]=(h[n+i]-sum(s[j]*s[n+i-j] for j in range(i+1,n)))/2
        return s
    def prod(A,B,i):
        return sum(A[j]*B[i-j] for j in range(max(0,i-len(B)+1),min(i+1,len(A))))
    S=sqroot(p,16)
    B=sqroot(S,8)
    G=[prod(S,S,i)-p[i] for i in range(16)]
    J=[prod(B,B,i)-S[i] for i in range(8)]
    L=[0]*5
    for j in reversed(range(1,5)):
        L[j]=G[j+8]-sum(L[k]*B[j+8-k] for k in range(j+1,5))
    E=[G[i]-prod(B,L,i) for i in range(9)]
    C=B[7]/2
    Y=[J[7],G[15],G[14],G[13],L[3]-C*L[4],E[7]-E[8]*B[7]]
    def proj(h):
        u=[z-h[8]*b for z,b in zip(h,B)]
        return [z.x for z in [u[6],u[5],u[3]-C*u[4]]]
    ll=[prod(L,L,i) for i in range(9)]
    last=arb_mat([proj(J+[Jet(0,[arb(0)]*6)]),proj(E),proj(ll)])
    return arb_mat([[z.x] for z in Y]),arb_mat([z.d for z in Y]),last.det(),L[4].x

seed=["0.32584724510015256","-0.026715461970793393","-0.02344109745056484",
      "0.035316629132818904","0.00007967429794277177","1.432387748898506"]

def check():
    g=arb(1)/10
    x=[arb(s).mid() for s in seed]
    for i in range(3):
        f,A,_,_=series(x,g)
        dx=A.solve(f)
        x=[(z-dx[i,0]).mid() for i,z in enumerate(x)]
    r=arb(2)**(-75)
    f,A,_,_=series(x,g)
    R=A.inv().mid()
    assert not R.det().contains(0)
    X=[v+arb(0,r) for v in x]
    G=g+arb(0,arb(2)**(-130))
    _,H,det,l4=series(X,G)
    f0,_,_,_=series(x,G)
    I=arb_mat([[int(i==j) for j in range(6)] for i in range(6)])
    U=I-R*H
    b=R*f0
    print("centres",*[s.str(33) for s in x],sep="\n")
    for i in range(6):
        rownorm=sum(abs(U[i,j]) for j in range(6))
        bound=abs(b[i,0])/r+rownorm
        print("relative image bound",bound.str(5))
        assert bound<1
    print("L4",l4.str(14),"det",det.str(14))
    assert not l4.contains(0) and not det.contains(0)
    print("PASS. For every |g-1/10|<=2^-130 a genuine zero of all six conditions"
          " exists in the box but cannot be evaluated using five products.")

if __name__=="__main__":check()
