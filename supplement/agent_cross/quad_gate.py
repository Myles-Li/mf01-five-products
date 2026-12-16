"""Low-weight final gate for z nonzero, score 176, quadratic quotient."""
from audit_d3 import moments,conv,prod,degree,here,write13,wt
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')

def compressed():
    (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,M,K)=moments(2)
    z,a,b,c,d,e,g=T.gens()
    W=P[:9]
    Z=[z**0,-2*z,z*z]
    delta=K[4]
    M=Z
    for _ in range(5):M=prod(M,W,10)
    u=[0*z]*11
    for j in range(4,11):
        u[j]=-sum(2*(3-i)*(i-j-1)*z**(11+j-i)*h[i] for i in range(j+2,16))
    v=[delta*x for x in u]
    v[3]=-conv(K,u,7)
    t=[0*z if n==7 else conv(M,v,n)/(7-n) for n in range(11)]
    Y=prod(W,t,10)
    A=Y[3]
    B=Y[4]-C[1]*A
    N=Y[5]-C[1]*B-C[2]*A
    res=[Y[i]-conv(C,[0*z]*3+[A,B,N],i) for i in range(11)]
    assert not any(res[:7])
    cB=C[1]/2
    m=W[3]-cB*W[2]
    C0=res[8]-W[1]*res[7]
    D0=res[10]-cB*res[9]-m*res[7]
    assert list(map(degree,[A,B,C0,D0]))==[17,18,22,24]
    # Check that an arbitrary coefficient at y^7 gives the stated translation.
    t[7]=z**0
    R=prod(W,t,10)
    assert [R[i]-Y[i] for i in [7,8,9,10]]==W[:4]
    n2=J[1]-W[1]*J[0]
    n3=J[2]-m*J[0]
    return T,delta,A,B,C0,D0,cB,n2,n3,J[0],E[0],F,L

def equations():
    T,delta,A,B,C0,D0,cB,n2,n3,j1,eta1,F,L=compressed()
    D=nmod_mpoly_ctx.get(('z','a','b','c','d','e','g','s','t'),13)
    z,a,b,c,d,e,g,s,t=D.gens()
    vv=(z,a,b,c,d,e,g)
    delta,A,B,C0,D0,cB,n2,n3,j1,eta1=[p.compose(*vv) for p in [delta,A,B,C0,D0,cB,n2,n3,j1,eta1]]
    q=2*B-cB*A
    eq=[2*delta*s*t-A,delta*t*n2-C0,g*z*z*t*j1-eta1,delta*t*n3-D0+s*q/2]
    eq1=[2*s*C0-A*n2,2*s*D0-A*n3-s*s*q,2*delta*s*eta1-g*z*z*A*j1]
    assert eq1[0]==n2*eq[0]-2*s*eq[1]
    assert eq1[1]==n3*eq[0]-2*s*eq[3]
    assert eq1[2]==g*z*z*j1*eq[0]-2*delta*s*eq[2]
    def weights(f):
        return {sum(i*w for i,w in zip(v,wt+(6,8))) for v in f.monoms()}
    assert list(map(weights,eq))==[{17},{22},{26},{24}]
    assert list(map(weights,eq1))==[{28},{30},{35}]
    # The unscaled L2 form reduces the last single-variable equation to weight 32.
    last=2*s*eta1-L[2].compose(*vv)*j1
    assert weights(last)=={32}
    print('Four equations in s,t at weights 17,22,26,24.')
    print('After eliminating t: 28,30,32, using delta*L2=g*z^2*A.')
    return eq,eq1[:2]+[last]

if __name__=='__main__':equations()
