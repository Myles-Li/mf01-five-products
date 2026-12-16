"""Check the columns used in the parallel section without recurrence168.recover."""
from parallel_line168 import *


def check():
    R,W,H,G,j,_,_,_=columns(True)
    M=mats()
    T=nmod_mpoly_ctx.get(tuple("abcdfhvugpsr"),13)
    X=T.gens()
    p,s,r=X[-3:]
    a,b,c,d,f,h,v,u,g=X[:9]
    O=0*a
    I=a**0
    def lift(t):return t.compose(*X[:9])
    W=list(map(lift,W))
    H=list(map(lift,H))
    B=root(H,8)
    beta=B[1]/2
    L=[p,beta*p,s-(B[2]+beta*B[1])*p]
    L.append(r-conv(B,L,3))
    V=[O]+prod(B,L,3)
    def coeff(i):
        return 2*(3-i)*H[i]+sum(((7+2*i-3*k)*V[k]*H[i-k]
                                for k in range(1,min(i+1,len(V)))),O)
    m=-coeff(5)/2
    V=[O]+prod(B,L+[m-conv(B,L,4)],5)
    assert V[1:6]==[p,3*beta*p,s,r,m] and not coeff(5)
    C=[coeff(i)for i in range(5)]
    # Solve degree 8..14 using the differential equation itself.
    def E(Y,n):
        new=[(6-i)*x for i,x in enumerate(W)]
        t=[I-Y[0]]+[-x for x in Y[1:]]
        dy=[i*x for i,x in enumerate(Y)]
        return conv(new,t,n)-conv(W,dy,n)-conv(H,C,n)
    Y=V+[O]
    expected=[coeff(6),E(Y,7)]
    for i in range(8,15):
        Y.append(E(Y,i)/(6+i))
        assert not E(Y,i)
    expected.extend(E(Y,i)for i in range(15,21))
    # Direct long division and first two rows of the normalized projection.
    q1=L[2]-(B[2]-beta*beta)*p/2
    q2=L[3]+beta*L[2]-B[3]*p/2
    expected.append(lift(j[0])*q2-lift(j[1])*q1)
    indices_used=[0,1,2,3,4,5,6,7,15]
    actual=[sum(lift(t)*val for t,val in zip(M[k],(I,p,s,r))) for k in indices_used]
    assert expected==actual
    assert not E(Y,0)
    print("All nine affine rows checked symbolically; no rank assumption")


if __name__=="__main__":
    check()
