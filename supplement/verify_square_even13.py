"""Even square at infinity. Check centered odd constraints and the two nested scales."""
from quartic_local13 import determinant,nmod_mpoly_ctx
from even_tail13 import red,val,tail,gradient
from math import comb
from fractions import Fraction
if not __debug__:raise RuntimeError("enable assertions")

def centered():
    R,F,L,J=gradient();a,b,c,s=R.gens()
    assert F.derivative(1)(2,1,0,0)!=0
    M=[[int(v(2,1,0,0))for v in L[k][:2]]for k in (3,5)]
    assert M==[[8,1],[8,12]] and determinant(M)%13
    T=nmod_mpoly_ctx.get(('x','h','t'),13);x,h,t=T.gens()
    S=(x*x+t)**7-h**13*x
    P=(x-h)**26*(x*x+t)
    G=S*S-P
    assert G[11,13,2]==10 and not any(m[0]==11 and m!=(11,13,2)for m in G.monoms())
    assert all(m[2]>=3 for m in G.monoms()if m[0]==9)
    print("center normalization",M)
def tails():
    T=nmod_mpoly_ctx.get(('x',),13);x,=T.gens()
    def col(p,t=1):
        v=p%((x*x+t)**7)
        return [int(v[i,])for i in (13,11,9)]
    A=[x**k for k in (25,23,21,15,13)]
    for X,d in [([A[0],A[3],A[4]],1),([A[0],A[1],A[3]+2*A[4]],11),(A[:3],1)]:
        assert determinant([col(p)for p in X])%13==d
    Y=x*x-1
    B=[x**13,Y**7//(x+1),(x**13-1)*Y]
    assert determinant([col(p,-1)for p in B])%13==1
    V=(x+1)**2+sum((-1)**i*(i+1)*x**i for i in range(13))
    assert [[int(f.compose(x-1)[k,])for k in (11,9)]for f in (x**12,x**11,V)]==[[1,1],[1,3],[1,0]]
    T,R=tail();h,z=T.gens()
    def X(j,i):
        return (R[j,i]+(2*h**13 if j==13+i else 0)+(2*z**13*(h+z)**(6-i)if j==19 else 0))/13
    assert X(7,6)==-2*(h+z/25)
    assert all(val(X(j,6).derivative(0)(1,1))>=1 for j in (9,11))
    assert [red(X(j,6)(1,1)/13)for j in (9,11)]==[9,1]
    assert [red(X(j,4)(1,1))for j in (9,11)]==[6,1]
    assert val(X(13,6)(1,1))>=1
    print("four odd matrices and translated low columns checked")
def endpoint():
    P=[Fraction(0)]*29;S=P[:15]
    # X^15*(X+2)^13
    for i in range(14):P[15+i]=comb(13,i)*2**(13-i)
    S[14]=1
    def g(i):
        return sum(S[k]*S[i-k]for k in range(max(0,i-14),min(14,i)+1))-P[i]
    for i in range(27,13,-1):S[i-14]=-g(i)/2
    assert all(not g(i)for i in range(14,29))
    def mod(q):return q.numerator*pow(q.denominator,-1,13)%13
    assert [mod(g(i)/13)for i in (12,11,9)]==[7,9,11]
    print("exceptional lifted coefficient",mod(g(9)/13))
if __name__=="__main__":centered();tails();endpoint()

