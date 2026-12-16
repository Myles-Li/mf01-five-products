"""The non-square z=0 boundary of the score-176 quadratic quotient."""
from audit_d3 import moments,conv,prod,degree,here,write13,wt
from ordinary27_columns import cases
from flint import nmod_mpoly_ctx,nmod_poly
from itertools import permutations
if not __debug__:raise RuntimeError('enable assertions')

def prep():
    (T,R,h,C,W5,cols,F,L,J,E,q,P),(I,A,K)=moments(2)
    z,a,b,c,d,e,g=T.gens()
    # Ubar_j = z^11 U_j for j=4..7.
    Ubar={j:-sum(2*(3-i)*(i-j-1)*z**(11+j-i)*h[i] for i in range(j+2,16)) for j in range(4,8)}
    psi=sum((K[4]*A[7-j]-A[4]*K[7-j])*Ubar[j] for j in range(4,8))
    phi=J[0]*E[1]-J[1]*E[0]
    assert degree(psi)==21 and degree(phi)==37
    old=cases(2,'quad_high')
    assert len(old)==32 and psi==6*old[7]
    # Compare with the direct coefficients y^22, y^23, y^24 of
    # (theta W)H - 2 W(theta H).  No use of the high rows.
    alpha=3*(3*e-z*d)*h[15]-6*z*e*h[14]
    beta=(3*e-z*d)*h[16]-4*z*e*h[15]
    chi=-2*e*h[16]
    for n,val in enumerate((z**2*alpha,z**2*beta,z**3*chi),22):
        assert val==sum((i-2*(n-i))*P[i]*h[n-i]for i in range(n-16,9))
    return old,psi,phi,K[4],J[0]

def syl(F,G):
    # F and G are polynomials in t, descending coefficients in F13[B].
    m,n=len(F)-1,len(G)-1
    Z=0*F[0]
    rows=[[Z]*i+F+[Z]*(n-i-1)for i in range(n)]
    rows+=[[Z]*i+G+[Z]*(m-i-1)for i in range(m)]
    out=Z
    for p in permutations(range(m+n)):
        sign=(-1)**sum(x>y for i,x in enumerate(p)for y in p[i+1:])
        term=sign+Z
        for i,j in enumerate(p):
            term=term*rows[i][j]
            if not term:break
        out+=term
    return out

def boundary():
    old,psi,phi,d3,j6=prep()
    T=nmod_mpoly_ctx.get(('A','B'),13)
    a,b=T.gens()
    W=prod([1+0*a,0*a,-1+0*a],prod([1+0*a,a,b],[1+0*a,a,b],4),6)
    subs=[0*a]+W[1:]
    assert [i for i,P in enumerate(old)if P.compose(*subs)]==[0,7]
    assert d3.compose(*subs)==a*(6*b+4)
    src=[old[0],psi,phi]
    inp=[]
    for eq in src:
        val=eq.compose(*subs)
        assert not val%a
        rem=val//a
        assert all(i%2==0 for i,j in rem.monoms())
        inp.append(rem)
    # New t=A^2, independent formula for the three boundary forms.
    B=nmod_poly([0,1],13)
    O=0*B+1
    J=[7*O,10*B**2+8*B+8,6*B**3+B**2+10*B+2,11*B**4+5*B**3+B**2+5*B+11]
    D=[O,3*B+6,8*B**2+9*B+5,B**3+2*B**2+8*B+10]
    H=[10*O,5*B**2+12*B+9,9*B**3+2*B**2+2*B+5,5*B**3+B**2+4,4*B**5+12*B**3+11*B**2+5*B+10]
    for co,actual in zip((J,D,H),inp):
        assert actual==sum(int(c)*a**(2*i)*b**j for i,f in enumerate(co[::-1])for j,c in enumerate(f.coeffs()))
    r1=syl(D,J)
    r2=syl(D,H)
    assert r1.gcd(r2)==O
    r11=B**11+12*B**10+5*B**9+B**8+8*B**7+8*B**5+6*B**4+4*B**3+10*B**2+9*B+3
    assert r1==9*(B+1)*r11
    assert pow(B,13**11,r11)==B and (B**13-B).gcd(r11)==O
    assert r11.gcd(D[-1]*(6*B+4)*B)==O
    print('res(D,J) =',r1)
    print('res(D,H) =',r2)
    print('gcd =',r1.gcd(r2))
    print('psi equals six times row 8.  Only rows 1 and 8 survive on the family.')
    print('The degree-eleven factor supplies boundary points with e*g*d3 nonzero.')
    print('All of them violate the necessary last-gate minor.')

if __name__=='__main__':boundary()
