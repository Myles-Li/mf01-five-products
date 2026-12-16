"""Infinity at a fourfold zero. All arithmetic is exact modulo 13."""
from quartic_local13 import *
from flint import nmod_mat
from itertools import combinations
if not __debug__:raise RuntimeError("enable assertions")
def bound():
    T=nmod_mpoly_ctx.get(('u','z'),13)
    u,z=T.gens();o=0*u;I=o+1
    F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
    assert not F and j==[o,o,I]
    X,L,El=proj([o]*12+[I])
    Y,_,_=proj([o]*11+[I])
    assert X[3]*Y[4]-X[4]*Y[3]==12
    for p,q in [(I,u),(o,I)]:
        A=[o]*9+[p,q]
        X,L,El=proj(A)
        g12=-(X[4]-2*X[3])/(I*(6-18))
        g11= -X[3]-9*g12
        X,L,El=proj(A+[g11,g12])
        assert not any(X)
        Q=last(L)
        d,e,f=El;r,s,t=Q
        det=determinant([j,El,Q])
        assert det.gcd(4*d*d*t-4*d*r*f+r*r)==1
        print("four columns",det.factor())
    X,L,El=proj([o]*9+[I,-2*I,3*I,-4*I])
    Y,_,_=proj([o]*12+[I])
    assert X[3]*Y[4]-X[4]*Y[3]==7

def inner():
    T=nmod_mpoly_ctx.get(('a','p','b','c'),13)
    a,p,b,c=T.gens();o=0*a;I=o+1
    R=[I,4*a,6*a*a+p,4*a**3+b+2*p*a,a**4+p*a*a+a*b+c]
    S=[I]
    for i in range(1,16):S.append(((R[i] if i<5 else o)-conv(S,S,i))/2)
    G=product_poly(S,S)
    J=p**4*c+3*p**3*b*b+5*p*p*c*c+9*p*b*b*c+4*b**4+3*c**3
    assert S[2]==a*a+p/2
    assert G[18]==6*(p**3+3*p*c+7*b*b)*J
    assert G[19]==10*b*G[16]-a*G[18]
    assert G[20]-(6*a*b+7*c+8*p*p)*G[16]-a*a*G[18]==5*(p*p*c+4*p*b*b+5*c*c)*J
    assert p*p*c-4*p*(p**3+3*p*c)/7+5*c*c==5*(c-p*p)**2
    assert not (p**4*c+15*p**6+5*p**2*c*c+45*p**4*c+100*p**6+3*c**3).compose(a,p,b,p**2)
    disc=256*c**3-128*p*p*c*c+144*p*b*b*c-27*b**4+16*p**4*c-4*p**3*b*b
    assert disc==3*J
    assert G[16].subs({'b':0})==-c*(p**2-4*c)*(p**4+6*p*p*c+2*c*c)
    assert G[21].subs({'b':0,'c':0})==12*a**13*p**4
    assert not G[16].compose(a,p,4*a**3+2*a*p,3*a**4+a*a*p)
    print("quartic derivative and discriminant")

def quad():
    T=nmod_mpoly_ctx.get(('x','r','t','z'),13);x,r,t,z=T.gens()
    U=x*x+t;D=x+r;N=U*D*D;S=U**7*D
    def diff(u):return sum(comb(13,i)//13*u**(13-i)*x**(2*i)for i in range(1,13))
    V=(diff(z)-diff(t))*N
    def col(P):return [sum(((x*0+int(c))*r**j*t**l*z**m for (i,j,l,m),c in (P%S).to_dict().items() if i==k),x*0) for k in (14,13,12,11,10,9)]
    P=[x**26,x**13,x**13*N,V]
    M=[col(p)for p in P]
    from itertools import combinations
    def minors(B):
     g=x*0
     for idx in combinations(range(len(B[0])),len(B)):
      g=g.gcd(determinant([[f[i]for i in idx]for f in B]))
     return g
    def sub(A,W):return [[p.compose(*W) for p in row]for row in A]
    I=x*0+1
    
    for Z,expected in [(0,t**10*(t+1)**6),(-1,t*t*(t+1)**14)]:
        A=sub(M,(x,I,t,Z*I))
        assert minors(A)==expected
    assert minors(sub(M,(x,x*0,I,x*0)))==1
    D=determinant([v[:4]for v in sub(M,(x,2*I,2*I,z))])
    assert D==4*(z+3)*(z-2)**8
    assert D(0,0,0,0)==4 and D(0,0,0,-4)==1
    Q=S.subs({'t':-1})//(x+1)
    Ms=sub([col(Q),col((x**13-1)*N),M[0],M[1]],(x,r,-I,-I))
    assert minors(Ms)==(r+1)**6*(r-1)**7
    # For p=0 at Z^2=-2, work directly modulo z^2+2 by synthetic division.
    A=S.compose(x,2*I,2*I,z)
    q=0*x
    for i in range(15,0,-1):
        f=sum(((x*0+int(c))*z**j for (k,h,l,j),c in A.to_dict().items()if k==i),x*0)
        q+=f*x**(i-1);A-=f*x**(i-1)*(x+z)
    def mod2(f):return f.compose(z,r,t,x)%(x*x+2)
    assert not mod2(A)
    B=sub([M[0],M[1],col(q),col((x**13-z**13)*N)],(x,2*I,2*I,z))
    assert mod2(determinant([v[:4]for v in B]))==2*x+8
    print('quadratic charts and two endpoint ranks')
    for s in (1,-1):
        def polar(a,k):return S.compose(x,-s*I,-I,z)**2//(x-a)**k
        def rank(C,n=6):
            vals=sub(C,(x,-s*I,-I,0*x))
            A=nmod_mat([[int(f(0,0,0,0))for f in w[:n]]for w in vals],13)
            assert A.rank()==len(C)
        rank(M[1:]+[col(polar(s,i))for i in (9,10)])
        if s==-1:rank([M[1]]+[col(polar(s,i))for i in (9,10,11,13)])
        else:
            rank([M[1]]+[col(polar(s,i))for i in (9,10)]+[col(polar(-s,8)),M[2]])
            rank([M[1],col(polar(1,9)),col(polar(-1,8)),M[2]],4)
    print('collision ranks')
def square():
    T=nmod_mpoly_ctx.get(('a','x'),13);a,x=T.gens();I=0*a+1;o=0*a
    b=-1-a
    M=[b*b,2*a*b,a*a+2*b,2*a,I]
    W=[o if i%2 or not i else I*(comb(13,i//2)//13)*(-1)**(13-i//2)for i in range(13)]
    K=product_poly(M,W)[:13]
    inv=[I]
    for i in range(1,13):
     inv.append(-sum(M[k]*b**(2*k-2)*inv[i-k]for k in range(1,min(i,4)+1)))
    V=[inv[i]*b**(24-2*i)for i in range(13)]
    assert V[10]==11*(a+2)**10*(a+1)**14
    assert V[9](-2,0)!=0
    h=o
    for i,j in combinations(range(9,13),2):h=h.gcd(V[i]*K[j]-V[j]*K[i])
    assert h==(a+1)**13
    assert K[12](-2,0)==4 and (K[12](-1,0)-2*K[11](-1,0))%13
    A=(1+x)**11/2
    B=(-A*((A*A)//x**13))%x**13
    assert not (A*B)[0,12]
    assert ((1+x)**9*(1+x)**4-1)%x**13==0
    assert (-110*pow(65536,-1,13))%13==11
    print('square charts')
if __name__=="__main__":
    bound();inner();quad();square()

