"""Frobenius calculation for (13,13) and (13,14)."""
from image_actions import *
from frob_square import product_poly
from square28 import coeff
import sys
if not __debug__:raise RuntimeError('enable assertions')
def hermite():
    from math import comb
    assert all(13%(2*i+1)==0 or (2*i+1)%13!=0 for i in range(13))
    assert comb(12,6)%13==1
    T=nmod_mpoly_ctx.get(('x','z','h','g'),13)
    x,z,h,g=T.gens()
    assert ((x-h)**2-z*z)**13==x**26-2*h**13*x**13+h**26-z**26
    assert g*(x-h)**13==g*x**13-g*h**13
    R,F,L,J,E,Q=depressed()
    b,c,d,e,f,u=R.gens()
    A=nmod_mpoly_ctx.get(('b','c','d','e','f','u','g','v'),13)
    B,C,D,H,K,U,V,W=A.gens()
    one=B*0+1;o=B*0
    M=[one,o,B,C,D,H,K]
    P=M+[o]*6+[-2*U*t for t in M]+[o]*6+[-W*t for t in M]
    P[19]+=V
    G,N,j,q,r=forms(P)
    def lift(t):return t.compose(B,C,D,H,K,U)
    for k in F:assert lift(F[k])==G[k]+(V if k==19 else o)
    assert list(map(lift,L+J+Q))==N+j+r
    assert q==[lift(t)+w*W for t,w in zip(E,[one,o,C])]
    print('shift and the scalar parameter in the last-gate equations checked',flush=True)
def verify_image(rebuild=True,unshifted=False):
    if unshifted:
        name='gamma3'
        if rebuild:run_image(3,94)
        R,F,*_=high()
        p,n,k,K,raw=data(name)
        assert all(m[0]>0 for m in K[90]+K[92])
        B,M=actions(name)
        h,r,W=primitive(B,M)
        assert h==r**13 and r.degree()==22
        z=projected(r,W)
    else:
        name='depr3'
        if rebuild:dep_image(3,110)
        R,F,L,J,E,Q=depressed()
        p,n,k,K,raw=data(name)
        assert k==57 and len(K[95])==22 and all(m[0]>0 for m in K[95])
        B,M=actions(name,wd)
        assert len(B)==44
        h,r,W=primitive(B,M)
        assert h==r and r.degree()==44 and W[1]==nmod_poly([0,1],13)
        def pair(G):
            v=[at(f,r,W)for f in G]
            return v[1],(v[2]-W[1]*v[0])%r
        A,B0=pair(J);D,H=pair(E);U,V=pair(Q)
        z=((A*V-B0*U)**2-4*(A*H-B0*D)*(D*V-H*U))%r
        assert all(not v for i,v in enumerate(r.coeffs()) if i%2)
        assert all(not v for i,v in enumerate(z.coeffs()) if i%2)
        assert r==nmod_poly([x for y in (4,5,4,6,8,8,7,6,6,10,5,1,2,8,4,0,6,11,6,5,1,12,1)for x in(y,0)],13)
    assert p==13
    assert z.gcd(r)==1
    assert at(F[19],r,W).gcd(r)==1
    for i in F:
        if i!=19:assert at(F[i],r,W)==0
    for X in M:assert X*M[0]==M[0]*X
    print(name,'polynomial',r,'resultant',z,'coprime',flush=True)
def same_value():
    R,F,*_=depressed()
    b,c,d,e,f,u=R.gens();o=0*b;one=o+1
    # W^5, in ascending powers of x^-1.
    m=[one,o,b,c,d,e,f]
    W=[one]
    for _ in range(5):W=product_poly(W,m)
    assert W[6]==5*f+20*b*d+10*c*c+10*b**3
    # W^(-3/2) = W^5, W^(3/4) = W^4 up to the orders needed.
    Z=[one]
    for _ in range(4):Z=product_poly(Z,m)
    assert sum(6*W[i]*Z[5-i]/(6-i)for i in range(6))==8*e+7*b*c
    sub=[b,c,d,4*b*c,-4*b*d-2*c*c-2*b**3,u]
    assert F[9].compose(*sub)==c*(3*b*d+3*c*c-b**3)
    j=(one/3-c*c)
    m=[one,o,one,c,j,4*c,-4*j-2*c*c-2]
    V=[one]
    for _ in range(5):V=product_poly(V,m)
    T=coeff(m[1:],2,18)
    A=T[17]-u*T[4];B=T[18]-u*T[5]
    assert V[19].gcd(A.resultant(B,5))==c
    print('gamma zero: differential conditions and final univariate gcd checked',flush=True)
if __name__=='__main__':
    hermite();same_value();verify_image('--cache' not in sys.argv)
    if '--both' in sys.argv:verify_image('--cache' not in sys.argv,True)
