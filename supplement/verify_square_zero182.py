"""Finite square family D3(0)=0, D3'(0) a unit. Residual column identities."""
from frob_square import nmod_mpoly_ctx,quad_obst,product_poly,conv
from math import comb
if not __debug__:raise RuntimeError("enable assertions")

def columns():
    T=nmod_mpoly_ctx.get(('a','b','c','r','t'),13)
    a,b,c,r,t=T.gens();o=0*a;I=o+1
    D=[b,a,I]
    U=[t,r,I]
    S=D[:]
    for _ in range(7):S=product_poly(S,U)
    assert product_poly(S,S)[14:26]==[r**13*f for f in product_poly(U,product_poly(D,D))[1:]]+[o]*6
    assert S[12].subs({'r':0,'t':0})==0
    assert S[12].derivative(4).subs({'r':0,'t':0})==7*b
    assert S[13].derivative(3).subs({'r':0,'t':0})==7*b
    # At r=0 solve 2 U^7 D V + x^13 U D^2 = 0 on x^14..x^25 through order t.
    # Multiply V by D, a unit in the expansion at x=0.
    D2=product_poly(D,D)
    DV=[3*t*f for f in D2[1:]]+[o,o]
    for i,f in enumerate(D2):DV[i+1]-=f/2
    U7=[o]*15
    for i in range(8):U7[2*i]=comb(7,i)*t**(7-i)
    Y=product_poly(U7,DV)
    H=[o]*13+product_poly([t,o,I],D2)
    assert all(not (2*Y[i]+H[i])%(t*t) for i in range(14,19))
    assert all(not (2*Y[i])%(t**3)for i in range(11))
    assert not (2*Y[11]+21*b*b*t*t)%(t**3)
    assert not (2*Y[12]-42*a*b*t*t)%(t**3)
    print("first simultaneous coefficients checked")

def affine():
    T=nmod_mpoly_ctx.get(('x',),13);x,=T.gens();o=0*x;I=o+1
    assert x*x-9*x-9==(x+2)**2 and x*x-2*x-2==(x+3)*(x+8)
    for a0,b0,answer in [(-3,2,8),(5,7,4),(-2,1,5)]:
        a,b=a0*I,b0*I
        assert not a+b+1 and b
        F,j,E,S,M,proj,last=quad_obst(a,b,o,I,'direct')
        assert not F
        W=[o if i%2 or not i else I*(comb(13,i//2)//13)*(-1)**(13-i//2)for i in range(25)]
        X=proj([o]*11+[b,-2*a])[0]
        Y=proj(product_poly(W,M)[:13])[0]
        assert X[3]*Y[4]-Y[3]*X[4]==answer
        print(a0,b0, X[3:],Y[3:],"det",answer)
if __name__=="__main__":
    columns();affine()

