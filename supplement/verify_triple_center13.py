"""Exact symmetric base and parity calculation in the finite AP center case."""
from flint import fmpq_mpoly_ctx, fmpq, nmod_mat, nmod_poly as Poly
from verify_triple_d13 import roots

if not __debug__:
    raise RuntimeError("enable assertions")


def exact():
    R=fmpq_mpoly_ctx.get(("x","a","b","A","z","t"))
    x,a,b,A,z,t=R.gens()
    W=(1-A*z)**13*(1+13*A*z+(a+91*A*A)*z*z+(b+13*A*a+455*A**3)*z**3)
    f=560*A**3+14*A*a+b
    assert W.derivative(3)==-13*z**4*(1-A*z)**12*f
    Q=1+14*A*z+(1+105*A**2)*z**2
    assert W.compose(x,1+0*a,-560*A**3-14*A,A,z,t)==(1-A*z)**14*Q
    r=1+t*A
    Y=x*x-r*r
    k=16*A*t
    d=t**2*(1+120*A*A)
    q=lambda y:y*y+k*y+d
    assert q(x-r)*q(-x-r)==Y**2+2*t*(16*A+8*t*A*A+t)*Y+d*(4*r*r-2*r*k+d)
    # Coefficient in the square-root moment applied to x Y^13.
    v=fmpq(1)
    for j in range(3):
        v=v*(-fmpq(1,2)-j)/(j+1)
    assert v==fmpq(-5,16)
    print("exact endpoint derivative, quadratic product and symmetric tangent checked")


def normalized():
    # Solve h9=0, h10=constant modulo 169. At t=0 the term in degree 13
    # used to separate F never enters h9,h10,d5.
    x=Poly([0,1],169)
    I=x**0
    def response(a,b):
        W=[I,13*x,a+91*x**2,b+13*x*a+455*x**3]+[I*0]*7
        for _ in range(13):
            for j in range(10,0,-1):
                W[j]-=x*W[j-1]
        h,d=roots(W)
        return h[9],h[10],d[5]
    n,h,_=response(I,0)
    n1,h1,_=response(I+13,0)
    n2,h2,_=response(I,13)
    assert (n1-n,h1-h,n2-n,h2-h)==(0,13,130,0)
    n,h,d=response(I-(h-int(h[0])),-n/10)
    assert not n and h==int(h[0])
    assert d==13*(-6*x**9-2*x**7+4*x**3)
    # The 2x2 moment matrix in the endpoint tilt and g is invertible.
    assert int(nmod_mat([[2,6],[1,7]],13).det())==8
    print("normalized cubic obstruction and implicit derivative checked")


if __name__=="__main__":
    exact()
    normalized()

