"""Check the two initial forms, the multiple branch and the final conics at x^4(x+1)^2."""
from quartic_local13 import *
if not __debug__:raise RuntimeError('enable assertions')

def first():
    T,S,G=quartic_lead()
    a,b,c=T.gens()
    assert S[1:5]==[2*a,a*a,7*b,6*a*b+7*c]
    assert G[16]==a**13*b+11*b**4*c+8*c**4
    assert G[18]==12*b*b*(b**4+4*c**3)
    assert G[16].compose(a,4*a**3,3*a**4)==G[18].compose(a,4*a**3,3*a**4)==0
    X,Y=[G[j].subs({'a':1})for j in (16,18)]
    assert X.derivative(1)(1,4,3)==12 and X.derivative(2)(1,4,3)==1
    assert X.resultant(Y,2)==b**11*(b-4)**13
    assert X.resultant(Y,1)==10*c**11*(c-3)**13
    # Verify the implicit multiple direction from (X^2+uX+t)^7(X+p).
    u,p,t=T.gens()
    U=[t,u,1+0*t];V=[p,1+0*t]
    for _ in range(7):V=product_poly(V,U)
    assert V[14]==p+7*u and V[13]==7*t+8*u*u+7*u*p
    P=2-7*u;C=(1-8*u*u-7*u*P)/7
    assert C(0,0,0)==2
    B=2*V[12].compose(u,P,C)
    D=2*(V[11].compose(u,P,C)-6*B)
    assert B(0,0,0)==4 and D(0,0,0)==3 and B.derivative(0)(0,0,0)!=0
    print('quadratic direction: kernel coordinate derivative',B.derivative(0)(0,0,0))
    print('quartic resultant',X.resultant(Y,2).factor())
def f9():
    T=nmod_mpoly_ctx.get(('r','b','c','d','e','f','g','h'),13)
    r,b,c,d,e,f,g,h=T.gens()
    A=[1+0*r,1+0*r,2*r,b*r**2,c*r**3,d*r**4,e*r**5,f*r**6,g*r**7,h*r**8]
    B=A[:1]
    for i in range(1,9):B.append((A[i]-conv(B,B,i))/2)
    assert not (conv(B,B,9)-A[9]-(1-b)*r**2)%r**3
    # Discriminant chart gives h_i=0 below 13 at d=0.
    Q=[1+0*r,1+0*r,2*r-3*r**2,r*r*(1-2*r)]+[0*r]*6
    B=Q[:1]
    for i in range(1,9):B.append((Q[i]-conv(B,B,i))/2)
    assert not conv(B,B,9)
def second():
    T,S,G=chart(12)
    r,d=T.gens()
    U=[d*d, 11*r*d*d+8*d**5,3*r*r*d*d+r*d**5,9*r**3*d*d+12*r*r*d**5+12*r*d**8+2*d**11]
    for i,L in enumerate(U,9):
        assert all(3*m[0]+m[1]>2+3*(i-9) for m in (G[i]-L).monoms())
    assert all(not G[i]%(d*d) for i in range(7,13))
    print('weighted normal form',U)
def finish():
    T=nmod_mpoly_ctx.get(('u','z'),13);u,z=T.gens();o=0*u;I=o+1
    F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
    assert not F and j==[o,o,I] and E==[I,2*I,3*I]
    W=[o if i%2 or not i else I*(comb(13,i//2)//13)*(-1)**(13-i//2)*z**(6-i//2)for i in range(13)]
    K=product_poly(W,M)[:13]
    Y,H,_=proj(K)
    assert Y[3].gcd(Y[4])==z*z
    for k,V in enumerate(([o]*9+[I,11+8*u,3+u,9+12*u+12*u*u+2*u**3],[o]*12+[I])):
        X,L,_=proj(V)
        assert X[3].gcd(X[4])==1
        h=X[3]*Y[4]-Y[3]*X[4]
        g=h if k else o
        for i in (3,4):
            l=[x*Y[i]-y*X[i]for x,y in zip(L,H)]
            for p in parallel(E,last(l)):
                g=g.gcd(p if k else h.resultant(p,0))
        print('last-gate gcd',g)
        assert g==z**(3 if k else 28)

if __name__=="__main__":
    first();f9();second();finish()

