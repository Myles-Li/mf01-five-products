"""Equal characteristic 13. Finite forbidden limits for score 176."""
from pathlib import Path
from math import comb
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from flint import nmod_poly,nmod_mpoly_ctx
from verify_finite27_square import (cols,rank,a,b,endpoint,strip,determinant,kernel6,cf,x)
from verify_finite27_right import roots,check
from verify_finite27_left import first,directions
if not __debug__:raise RuntimeError('enable assertions')

def cached_relations():
    from verify_finite27_equal import first as zero1,second as zero2
    from verify_finite27_overlap import check as rise
    for k in (1,2):
        zero1(k,True)
        zero2(k,True)
    rise(1,True)

def square_limits():
    F,j,G,L,E,last=cols(11)
    assert rank(G)==b*b
    for m in (0,1):
        ids,F,j,G,L,E,last=endpoint(11,m,1-m)
        f=strip(F)
        _,_,eta,q=kernel6(G,L,E,last)
        det=determinant([j,eta,q])
        assert det.gcd(f)==1
        if m==0:assert f==6*(a+1) and det%f==10
        if m==1:assert f==12*(a*a+9*a+10) and det%f==2*a+4
        print('One external root:',ids,f,det%f)
    for m in (0,1,2):
        ids,F,j,G,L,E,last=endpoint(11,m,2-m)
        if m==1:
            assert F==6
            continue
        assert F==0 and not any(j)
        v,l,eta,q=kernel6(G,L,E,last)
        assert v==([0,3,3,3,4,1]if m==0 else [11,1,10,3,9,1])
        print('Pure endpoint roots:',ids,v,l,eta,q)
    first()
    directions()
    # Cubic direction in equal characteristic, no terms of size 13.
    v=1+a*x**2+b*x**3
    assert cf(v**10,5)==-a*b and cf(v**10,6)==3*a**3+6*b*b
    p=(1+x)**8
    assert [[cf(p*x**j,i)for j in (1,2)]for i in (9,10)]==[[1,8],[0,1]]
    # Right endpoint: 4 coefficients.
    h,d=roots(4)
    assert check(4,[d[6],h[11],h[12],h[13]],h[14]**3)==(1366,720,717)
    u,v,w,l=h[1].context().gens()
    def at(f):return f.compose(2*u,u*u+2*v,2*u*v,v*v)
    assert at(d[6])==7*(u*u+9*v)*(u**4+6*u*u*v+2*v*v)
    M=[[at(h[i].derivative(j))for j in (2,3)]for i in (11,12)]
    assert determinant(M)==10*v**8
    print('Square directions OK.')

T=nmod_poly([0,1],13)
one=T**0
zero=0*T
def conv(A,B,k):return sum((a*B[k-i] for i,a in enumerate(A) if 0<=k-i<len(B)),zero)
def mul(A,B,n):return [conv(A,B,k)for k in range(n+1)]
def pi(B,E):
    y=[E[i]-E[0]*B[i]for i in range(6)]
    return [y[2],y[3],y[5]-B[1]*y[4]/2]
def det(A,B):return A[0]*B[1]-A[1]*B[0]
def yroot(S):
    B=[one]
    for i in range(1,9):B.append((S[i]-conv(B,B,i))/2)
    J=[conv(B,B,i)-S[i]for i in range(9,14)]
    return B,J[0],[J[1],J[2],J[4]-B[1]*J[3]/2]

def centered():
    X=T
    assert ((X-1)**26-4)-(X**26-1)==-2*(X**13+1)
    for i in (1,2):assert ((X**13-1)*(X+1)**(13-i))*(X+1)**i==X**26-1
    # M=(X^2+t)(X-1)^4. Its root for the leading rows is (X^2+t)^7 (X-1)^2.
    D=[one]
    for i in range(7):D=mul(D,[one,zero,T],2*i+2)
    assert yroot(mul(D,[one,-2*one,one],16))[1]==4*T**4
    D=[T,1-2*T,T-2,one]
    M=mul(D,D,6)
    B,F,j=yroot(D[::-1]+[zero]*13)
    assert not F
    E=[one,M[5],M[3]-B[1]*M[4]/2]
    def project(X):
        H=X[::-1]
        L=[]
        for i in range(4):L.append(H[i]-conv(B,L,i))
        r=[H[i]-conv(B,L,i)for i in [4,5]]
        return [L[1]-B[1]*L[0]/2,r[1]-B[1]*r[0]],L
    def col(n):return [comb(n,i)*one for i in range(13)]
    V=[one]
    for _ in range(24):V=mul(D,V,12)
    assert mul(M,V,12)==[T**26]+[zero]*12
    A,L=zip(*(project(f)for f in [V,col(12),col(11)]))
    z=[det(A[(i+1)%3],A[(i+2)%3])for i in range(3)]
    l=[sum(c*v for c,v in zip(z,h))for h in zip(*L)]
    Q=pi(B,mul(l,l,5))
    def common(v):return (v[1]-E[1]*v[0]).gcd(v[2]-E[2]*v[0])
    assert common(j)==T**13 and common(Q)==T**26
    assert [[int(x[0])for x in row]for row in A[1:]]==[[7,0],[1,3]]
    print('Parallelism gcds',common(j),common(Q),'; t=0 determinant',z[0][0])
    # Moving square/nearby quadratic coordinates when t=0.
    C=nmod_mpoly_ctx.get(('X','r','d'),13)
    X,r,d=C.gens()
    y=X+r;Z=y*y+d;R=Z**7-r**13*y
    residual=R**2-(X**26+d**13)*Z
    assert residual==-r**26*d-2*r**13*d*y*Z*sum(Z**(5-i)*y**(2*i)for i in range(6))
    assert (residual//(r**13*d)).subs({'r':0,'d':0})==-12*X**13
    print('Centered pole normalizations and moving quadratic identity OK.')

if __name__=='__main__':
    if '--cache' in sys.argv:cached_relations()
    square_limits()
    centered()
    print('Finite arc checks for score 176 OK.')
