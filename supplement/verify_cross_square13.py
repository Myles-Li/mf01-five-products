"""Unrestricted finite double-zero squares. No order-14 equation is used."""
from frob_square import nmod_mpoly_ctx, quad_obst, parallel, determinant, product_poly
from math import comb
if not __debug__:raise RuntimeError("enable assertions")

def tests():
    T=nmod_mpoly_ctx.get(('a',),13);a,=T.gens();o=0*a;I=o+1
    for b in [6*a*a,10*a*a]:
        F,j,E,S,M,proj,last=quad_obst(a,b,o,I,'direct')
        assert not F and E[0]==I and E[1]==2*a
        W=[o if i%2 or not i else I*(comb(13,i//2)//13)*(-1)**(13-i//2) for i in range(25)]
        (X,L,_),(Y,H,_)=map(proj,[[o]*11+[b,-2*a],product_poly(W,M)[:13]])
        d=X[3]*Y[4]-Y[3]*X[4]
        g=k=d
        for i in (3,4):
            V=[u*Y[i]-v*X[i] for u,v in zip(L,H)]
            g=g.gcd(determinant([j,E,last(V)]))
            for f in parallel(E,last(V)):k=k.gcd(f)
        print("b =",b,"two-column determinant",d.factor(),"gcds",g,k)
        assert k==a**3
        if b==6*a*a:
            assert g==a**3 and X[3]==a*a
        else:
            assert not any(j) and X[3]==5*a*a
            assert d.gcd(Y[3]).gcd(Y[4])==a
def high():
    T=nmod_mpoly_ctx.get(('v','r','d'),13);v,r,d=T.gens();o=0*r;I=o+1
    F,j,E,S,M,proj,last=quad_obst(I,10+v,r*r/4+d,I,'direct',shift=r)
    dv=[];c4=[]
    for h in [F]+j:
        f=h.subs({'v':0})
        assert not f%(d**4)
        dv.append(int(h.derivative(0)(0,0,0)))
        c4.append(int((f//d**4)(0,0,0)))
    assert dv==[6,0,0,0] and c4==[11,12,0,0]
    D=[10+v,I,I]
    E=product_poly([r/2,I],D)
    P=[(r/2)**13*f for f in E]+[o]*9+E
    assert [f.subs({'d':0})for f in S]==P
    print("b=10, derivative and d^4 coefficient",dv,c4)
if __name__=="__main__":tests();high()

