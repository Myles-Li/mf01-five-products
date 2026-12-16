"""Infinite triple, high rows and last-gate projections. See TRIPLE_INFINITY13.md."""
from math import comb

from flint import nmod, nmod_mat, nmod_poly as Poly
from verify_triple13 import P, col, K, x, M
from verify_triple_d13 import roots
from even_tail13 import tail, red
from lastgate import forms

if not __debug__:
    raise RuntimeError("enable assertions")


def n(k):
    return nmod(k,13)


def endpoint():
    _,R=tail()
    assert R[7,6].derivative(0).is_constant()
    assert R[7,6](1,0)==-26 and R[7,6](0,25)==-26
    for j,m,b in [(9,9,6),(11,1,1)]:
        assert red(R[j,6](1,1)/169)==m
        assert red(R[j,6].derivative(0)(1,1)/169) in range(13)
        assert red(R[j,4](1,1)/13)==b
    assert red(R[13,6](1,1)/169) in range(13)
    for j in range(7,26):
        for i in range(7):
            v=R[j,i]
            t,z=v.context().gens()
            if j==i+13:
                v+=2*t**13
            if j==19:
                v+=2*z**13*(z+t)**(6-i)
            assert all(red(c)==0 for c in v.coeffs())
    print("long division and exceptional endpoint coefficients checked")


def columns():
    def odd(f):
        v=col(f)
        return [v[i] for i in [0,2,3,4,7]]
    T=x**13*M
    G=x**13
    m9=P(1,9)+P(-1,9)
    m10=P(1,10)-P(-1,10)
    basis=[m9,m10,T,G]
    inv=nmod_mat([odd(f)[:4] for f in basis],13).transpose().inv()
    def corr(f):
        v=odd(f)
        b=[int(y) for y in (inv*nmod_mat(4,1,v[:4],13)).entries()]
        r=odd(f-sum(a*g for a,g in zip(b,basis)))
        assert not any(r[:4])
        return b+[r[4]]
    assert corr(x**25)==[1,8,8,8,2]
    assert corr(x**23)==[7,1,1,3,6]
    assert corr(x**21)==[3,0,7,5,2]
    assert corr(x**25-4*x**23)[1:]==[4,4,9,4]
    assert corr(-x**25+x**23+x**21)[1:]==[6,0,0,6]
    h=col(K+2*(P(1,9)-P(-1,9)))
    assert h[:7]==[0]*5+[9,1]
    r=col(-2*(8*(P(1,9)-P(-1,9))+P(1,10)+P(-1,10)))
    assert r[:7]==[0]*5+[6,1]
    assert 6*8%13==9 and (15+7*3)%13==10 and (15+7*2)%13==3
    print("endpoint columns, 13 correction and symmetric kernel checked")


def boundary(l):
    # Direct root recursion on P=x^26 N in the variable z=t^3.
    # With 13/t^9 = 9, both z^4 and 13*z enter the requested layer.
    z=Poly([0,1],169)
    c=12*(1+l)
    h=[z**0,-3*z**0,3+c*z,-1+(1-c)*z]
    k=[z**0,3*z**0,3+c*z,1+(c-l)*z]
    N=[sum(h[j]*k[i-j] for j in range(max(0,i-3),min(3,i)+1)) for i in range(7)]
    H,U=roots(N+[0*z]*19)
    r=[H[19]-H[17],H[21]-2*H[19]+H[17],sum(H[j]*U[25-j]for j in range(17,26))]
    out=[]
    for f in r:
        assert not int(f[0]) and all(int(f[i])%13==0 for i in range(1,4))
        out.append(n(int(f[1])//13)*9+n(int(f[4])))
    return out


def critical():
    W=lambda k:n((-1)**(k+1))/k
    def colx(j):  # x^(2j+1)
        return [n(comb(j,k))/2 for k in [6,5,3]]
    X=colx(12)
    T=[n(comb(6,k))/2-v for k,v in zip([3,2,0],colx(6))]
    assert X==[7,6,6] and T==[3,11,10]
    for l0 in [3,9]:
        l=n(l0)
        c=12*(1+l)
        h10=-24*c*c*(1-l*l)
        h12=-4*(1-l)
        d=n(-30)
        y=[n(2**9)*(h10+9*h12),n(2**10)*5*h12,n(0)]
        k=[d*(1-l)*(W(5)+4*W(6))/4,d*(1-l)*(W(4)+4*W(5))/4,
           d*3*(1-l)*(W(2)+4*W(3))/8]
        u=[a+b for a,b in zip(y,k)]
        assert u==boundary(l0)
        assert int(nmod_mat([X,T,u],13).det())=={3:9,9:10}[l0]
    print("weight 12 at ell=1/9 by two independent expansions checked")


def fifth():
    # Polynomial encoding of t^2 and the ratio l, l^5=1. At the layers
    # used below no monomial l^k has k>=20, so the encoding is injective.
    z=Poly([0]*20+[1],169)
    l=Poly([0,1],169)
    I=z**0
    a=[I,-3*I,3+z,-1-z+6*z**2]
    b=[I,3*I,3+z*l,1+z*l-6*(z*l)**2]
    N=[sum(a[j]*b[i-j] for j in range(max(0,i-3),min(3,i)+1))for i in range(7)]
    F,L,J,E,Q=forms(N+[0*z]*25)
    def layer(f,i=5):
        w=[n(int(f[i*20+j])) for j in range(i+1)]
        if i==5:
            assert not int(f[0])%13
            w[0]+=n(int(f[0])//13)*9+w[5]
        return list(map(int,w[:5]))
    assert layer(F[9],3)==[0]*4
    assert all(layer(F[i])==[0]*5 for i in [17,18,19,21,25])
    assert [layer(f) for f in L]==[[c,0,0,0,0] for c in [6,0,12,0]]
    assert layer(J[1],3)==[3,0,0,10]
    assert layer(J[2],3)==[7,0,0,6]
    print("ell=1/10 quotient and fourth root from a degree-32 input checked")


if __name__=="__main__":
    endpoint()
    columns()
    critical()
    fifth()

