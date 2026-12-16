"""Rigorous C5 >= 156 certificate, Python standard library only.
Only the integer checks below carry proof weight. Decimal finds a trial inverse.
This file never imports the search code. See LOWER156.md.
"""
from pathlib import Path
from fractions import Fraction
from decimal import Decimal, localcontext
from math import comb

if not __debug__:
    raise RuntimeError("Do not disable assertions.")
N = 23
D = 2*10**80
K = D**8

def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h

def add(*args):
    return [sum(f[i] for f in args if i<len(f))
            for i in range(max(map(len,args)))]

def scale(a,f):
    return [a*z for z in f]

def program(y):
    """Integer coefficients of D^8 P. All 23 inputs are multiples of 1/D."""
    assert len(y)==N and y[7]%2==0
    r,l,m,a,b,c,d,k,t,h,n,v,e,f,g=y[8:]
    C=[0,0,0,y[7]//2,D]                            # D C
    B=y[:8]+[D]                                     # D B
    U=add(scale(r,C), [0,m*D,l*D])                  # D^2 U
    S=add(scale(D**2,mul(B,B)),scale(-1,mul(U,U)),  # D^4 S
          scale(r*r*D,B),scale(a*D**2,C),[d*D**3,c*D**3,b*D**3])
    V=add(scale(k,B),scale(t,C),[0,n*D,h*D])        # D^2 V
    P=add(mul(S,S),scale(-D**4,mul(V,V)),           # D^8 P
          scale(k*k*D**2,S),scale(v*D**6,B),scale(e*D**6,C),
          [0,g*D**7,f*D**7])
    assert len(P)==33 and P[-1]==K
    return P

def jet(p,x,j):
    return sum(c*comb(i,j)*x**(i-j) for i,c in enumerate(p) if i>=j)

def F(y):
    p=program(y)
    return [jet(p,-1,j) for j in range(1,12)]+[jet(p,1,j) for j in range(1,13)]

def jacobian(y):
    # Differentiate by exact 8th-degree interpolation. Check all monomials.
    weights={-4:3,-3:-32,-2:168,-1:-672,1:672,2:-168,3:32,4:-3}
    for k in range(9):
        assert sum(w*j**k for j,w in weights.items())==840*int(k==1)
    cols=[]
    for i in range(N):
        z=y.copy()
        col=[0]*N
        for j,w in weights.items():
            z[i]=y[i]+j*D
            col=add(col,scale(w,F(z)))
        cols.append(col)
    return list(zip(*cols))   # Jacobian multiplied by 840 K

def trial_inverse(A,den):
    # This calculation only chooses an integer matrix to be certified exactly.
    with localcontext() as ctx:
        ctx.prec=70
        V=[[Decimal(a)/den for a in row]+[Decimal(int(i==j)) for j in range(N)]
           for i,row in enumerate(A)]
        for i in range(N):
            j=max(range(i,N),key=lambda k:abs(V[k][i]))
            V[i],V[j]=V[j],V[i]
            V[i]=[x/V[i][i] for x in V[i]]
            for j in range(N):
                if j!=i:
                    V[j]=[b-V[j][i]*a for a,b in zip(V[i],V[j])]
        L=10**30
        return [[round(a*L) for a in row[N:]] for row in V],L

def check():
    vals=Path(__file__).with_name('centre156.txt').read_text(encoding='ascii').split()
    y=[2*round(Fraction(s)*10**80) for s in vals]
    assert len(y)==N and max(map(abs,y))<410*D
    p=program(y)
    gap=jet(p,1,0)-jet(p,-1,0)
    assert 633*K<gap<634*K
    assert 90*K<2*p[0]-jet(p,1,0)-jet(p,-1,0)<91*K
    assert 139971*K<jet(p,-1,12)<139972*K
    assert 88556*K<jet(p,1,13)<88557*K
    assert max(map(abs,F(y)))*10**60<K
    print("PASS endpoints, leading jets, residual below 10^-60")
    # W(t)=(1+t)^31 P'((t-1)/(t+1)); the input P here is scaled by K.
    def coeff(j,k):
        return sum(comb(j,i)*(-1)**(j-i)*comb(31-j,k-i)
                   for i in range(j+1) if 0<=k-i<=31-j)
    for k in range(11,20):
        a=sum((j+1)*p[j+1]*coeff(j,k) for j in range(32))
        assert a>10**9*K
    print("PASS all nine potentially nonzero coefficients are strictly positive")
    A=jacobian(y)
    R,L=trial_inverse(A,840*K)
    assert max(sum(map(abs,row)) for row in R)<100*L
    den=L*840*K
    for i,row in enumerate(R):
        err=[int(i==j)*den-sum(a*b for a,b in zip(row,col))
             for j,col in enumerate(zip(*A))]
        assert sum(map(abs,err))*100<den
    print("PASS inverse norm below 100, defect below 1/100")
    # Coefficient l1 majorants in (x,parameters) with parameter weight 512.
    W=512
    B=1+8*W
    C=1+W//2
    U=W*C+2*W
    S=B**2+U**2+W**2*B+W*C+3*W
    V=W*B+W*C+2*W
    M=S**2+V**2+W**2*S+W*B+W*C+2*W
    assert M*2**32<10**37
    assert M*32*2**31*8*Fraction(1,10**50)<1
    rad=Fraction(1,10**50)
    assert Fraction(1,100)+100*10**39*rad<Fraction(1,2)
    assert 100*Fraction(1,10**60)<rad/2
    assert 2*10**38*rad<1
    print("PASS contraction, invariant box, endpoint separation and exact orders 12 and 13")
    print("Certified C5 >= 156")

if __name__=='__main__':check()
