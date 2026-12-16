"""Two nested scales for a double zero at x=0 in the square family."""
from math import comb
from fractions import Fraction
from frob_square import nmod_mpoly_ctx,quad_obst,determinant,product_poly
from inner13 import scaled
if not __debug__:raise RuntimeError("enable assertions")

def lead():
    T=nmod_mpoly_ctx.get(('r','t','z'),13)
    r,t,z=T.gens();o=0*r;I=o+1
    h=[I]
    for k in range(1,15):
        h.append(((r if k==1 else t if k==2 else o)-sum(h[l]*h[k-l]for l in range(1,k)))/2)
    F=product_poly(h,h)
    D=r*r-4*t
    assert F[15]==8*r**13*D and not F[16] and F[17]==6*r**13*D**2
    assert all(not f%(r**13*D**2) for f in F[16:22])
    for a,b in ((1,6),(1,10)):
        f,j,E,S,M,proj,last=quad_obst(I*a,I*b,o,I,'direct')
        A=[proj([o]*i+[I])[0][3:]for i in (12,11)]
        assert not f and determinant(A)
        print("upper two columns",a,b,A,determinant(A))
    print("truncated monic quadratic checked")

def rational(r,t,z):
    Q=Fraction
    P=[Q(0)]*29;S=[Q(0)]*15
    for i in range(14):
        for j,m in enumerate([t,r,1]):P[2*i+j]+=comb(13,i)*(-z*z)**(13-i)*m
        if i<13:P[2*i+1]-=Q(26*z*comb(12,i)*(-z*z)**(12-i)*(z*z+r*z+t),2*i+1)
    S[14]=1
    def g(i):return sum(S[k]*S[i-k]for k in range(max(i-14,0),min(14,i)+1))-P[i]
    for i in range(27,13,-1):S[i-14]=-g(i)/2
    assert all(not g(i) for i in range(14,29))
    def mod(f):return f.numerator*pow(f.denominator,-1,13)%13
    return mod(g(12)/13)

def deeper():
    A=[rational(*v)for v in [(0,1,0),(0,-1,1),(2,1,0),(-2,1,1)]]
    assert A==[5,0,0,7]
    U=scaled()
    assert U[:2]==[[5,9,6,6],[4,10,0,10]]
    assert (5*10-9*4)%13
    T=nmod_mpoly_ctx.get(('x',),13);x,=T.gens()
    Y=x*x-1;D=(x+1)**2
    L=D+sum((-1)**i*(i+1)*x**i for i in range(13))
    assert not (L*D-D*D-1)%x**13
    assert not L[12,] and L[11,]==1
    P=Y**7//(x+1);Q=((x**13-1)*Y)%(Y**7)
    assert [P[12,],P[11,],Q[12,],Q[11,]]==[12,7,0,5]
    print("degree 12 /13",A,"smaller scale and the two endpoint tails checked")
if __name__=="__main__":lead();deeper()

