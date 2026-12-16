"""Exact real membership in the five-product class for degree 32 rational inputs.

Uses python-flint. All root decisions are on rational polynomials of degree <=2.
See NORMAL_FORM.md. The degree parameter is essential.
"""
from flint import fmpq_poly as Poly, ctx
ctx.threads=1
x=Poly([0,1])
z=x  # indeterminate in the auxiliary equations
def poly(v):
    return Poly([v])

def root_part(P):
    """Polynomial part of the Laurent square root, chosen monic."""
    n=P.degree()//2
    if P.degree()!=2*n or P[2*n]!=1:
        raise ValueError("monic polynomial of even degree required")
    vals=[P[2*n]]
    for j in range(1,n+1):
        vals.append((P[2*n-j]-sum(vals[i]*vals[j-i] for i in range(1,j)))/2)
    return Poly(vals[::-1])

def positive_common(fs):
    """Is there a strictly positive common real root? Includes zero polynomials."""
    f=Poly([])
    for g in fs:
        f=f.gcd(g)
    if f.is_zero():return True
    if f.degree()==0:return False
    if f.degree()==1:return f[0]*f[1]<0
    if f.degree()!=2:raise ArithmeticError("unexpected auxiliary degree")
    a,b,c=f[2],f[1],f[0]
    return b*b>=4*a*c and (a*c<0 or a*b<0)

def fourth(J,B):
    """Whether J=D^2-d4^2 B mod V2, for D in V2 and deg(J)<=6."""
    if J.degree()>6:return False
    if not J[6] and not J[5]:return True  # d4=0
    c=B[7]/2
    Y=poly(J[6])+z*(B[6]-c*c)
    Z=poly(J[5])+z*B[5]-c*Y
    rhs=poly(J[3]-c*J[4])+z*(B[3]-c*B[4])
    return positive_common([2*Y*Z-c*Y*Y-4*z*(rhs+c*c*Z)])

def membership(P):
    """Return (decision, first failed condition or successful branch)."""
    if P.degree()!=32:raise ValueError("only for degree 32")
    P=P/P[32]
    S=root_part(P)
    B=root_part(S)
    G=S*S-P
    J=B*B-S
    if G.degree()>12:return False,"sqrt gap"
    if J.degree()>6:return False,"fourth-root gap"
    c=B[7]/2
    L=G//B
    L=L-poly(L[0])
    if L[3]!=c*L[4]:return False,"quotient"
    E=G-B*L
    def remove(Q):
        return Q-Q[8]*B
    def proj(Q):
        T=remove(Q)
        return (T[6],T[5],T[3]-c*T[4])
    if remove(E)[7]:return False,"degree 7"
    if not fourth(J,B):return False,"fourth gate"
    if L.is_zero() and fourth(remove(E),B):
        return True,"zero degree-8 coefficient"
    eqs=[poly(r)+4*j*z**2-4*e*z for j,e,r in zip(proj(J),proj(E),proj(L*L))]
    if positive_common(eqs):return True,"positive square"
    return False,"last gate"

def test():
    if not __debug__:raise RuntimeError("Assertions required")
    from random import Random
    rng=Random(3205)
    def lin(V):
        return sum((rng.randint(-3,3)*q for q in V),Poly([]))
    count=0
    # Independent forward circuits. Include special gates with identical factors.
    for mask in range(8):
        for _ in range(4):
            V=[poly(1),x]
            for i in range(5):
                a=V[-1]+lin(V[:-1])
                b=a if (i>=2 and (mask>>(i-2))&1) else V[-1]+lin(V[:-1])
                V.append(a*b)
            P=-7*V[-1]+lin(V[:-1])
            yes,why=membership(P)
            assert yes,(mask,P,why)
            count+=1
    assert positive_common([z*z-2,3*z*z-6])
    assert not positive_common([z*(z+1)])
    assert not positive_common([z-1,z-2])
    assert not positive_common([z*z+1])
    assert positive_common([Poly([])])
    # x^6 alone passes: (x^4-x^2/2)^2 - x^8 = -x^6+x^4/4.
    assert membership(x**32+x**6)[0]
    for wrong,reason in [(x**15,'sqrt gap'),(x**11,'quotient'),
                         (x**7,'degree 7'),(x**5+x**3,'last gate'),
                         (x**12+x**6,'last gate')]:
        decision,where=membership(x**32+wrong)
        print(wrong,decision,where)
        assert not decision and where==reason
    print("PASS",count,"forward circuits, root tests and negative controls")
if __name__=='__main__': test()
