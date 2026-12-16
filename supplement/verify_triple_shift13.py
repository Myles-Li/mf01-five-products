"""Pure center motion at the finite triple: scalar coefficients and last rows."""
from flint import nmod_poly as Poly, nmod_mpoly_ctx
from verify_triple_d13 import roots

if not __debug__:
    raise RuntimeError("enable assertions")


def main():
    R=nmod_mpoly_ctx.get(("a","b"),13)
    a,b=R.gens()
    o=0*a
    h,d=roots([o+1,o,a,b]+[o]*9)
    D=a**3-3*b**2
    assert h[9:13]==[10*b*D,8*a**2*D,a*b*D,(-6*a**3-3*b**2)*D]
    assert d[5:7]==[-a*b,3*a**3+6*b*b]
    A=Poly([0,1],169)
    w=[A**0,13*A,91*A**2,455*A**3]+[A*0]*10
    for _ in range(13):
        for j in range(13,0,-1):
            w[j]-=A*w[j-1]
    h,d=roots(w)
    for i,k in enumerate([5,11,10,7],9):
        assert h[i]==13*k*A**i
    assert h[13]*13==-13*A**13/2
    assert d[5]==13*11*A**5
    assert 8*8%13==12 and 9*10%13==12 and (-9+2*3)%13==10
    # Last two directions after eliminating the five high equations.
    assert (8*10)%13==2 and (8*6)%13==-4%13
    assert (2*3*2)%13!=0
    print("pure shift: four polar terms, six scalar corrections and direction tests checked")


if __name__=="__main__":
    main()

