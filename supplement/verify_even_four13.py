"""The even fourfold zero at infinity. Exact odd-direction matrices and tail divisibility."""
from even_tail13 import tail,red,val
from verify_tail182 import odd,determinant
from lastgate import forms
from flint import nmod_mat,nmod_mpoly_ctx,fmpq_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')

def even_data():
    T=fmpq_mpoly_ctx.get(('r','s'));r,s=T.gens();o=r*0;I=o+1
    P=[I,o,I,o,2*r-3*r*r,o,(1-2*r)*r*r+s]+[o]*25
    F,L,*_=forms(P)
    V=[F[18],L[0],L[2]]
    assert all(all(val(c)>=1 for c in f.subs({'s':0}).coeffs())for f in V)
    assert [red(f(0,0)/13)for f in V]==[11,2,9]
    assert [red(f.derivative(1)(0,0))for f in V]==[12,6,10]
    assert [(x+11*y)%13 for x,y in zip((11,2,9),(12,6,10))]==[0,3,2]

def matrices():
    T,L,J=odd()
    def v(f):return int(f(1,0,0,0))
    assert list(map(v,J))==[3,1,0]
    ids=(3,5,7,9,11,13,0,19)
    M=[[v(z)for z in row]for row in zip(*(L[k]for k in ids))]
    assert nmod_mat([[row[i] for i in (0,1,6,7)]for row in M[:5]],13).rank()==4
    R=[[(3*r-e)%13 for r,e in zip(M[6],M[5])],[(3*r-e)%13 for r,e in zip(M[9],M[8])]]
    V,W=3,2
    g=[V**2*(V*h5-W*h3)+(V*z3-W*z5)*(2*V*W-10*V**2)for h5,h3,z3,z5 in zip(M[13],M[12],M[9],M[6])]
    for rows,expected in [(R,[4,5,0,4,8,6,11,1]),([M[11],g],[5,6,2,9,0,2,8,1])]:
        N=nmod_mat(M[:5]+rows,13)
        assert N.rank()==7 and not any(int(v)for v in (N*nmod_mat(8,1,expected,13)).entries())
        print('kernel',expected)

def tails():
    T,R=tail();h,z=T.gens();T2=nmod_mpoly_ctx.get(('x',),13);x,=T2.gens()
    def X(j,i):
        f=(R[j,i]+(2*h**13 if j==13+i else 0)+(2*z**13*(h+z)**(6-i) if j==19 else 0))/13
        assert all(val(q)>=0 for q in f.coeffs())
        return f
    def cv(f):return sum((red(v)*x**k[0] for k,v in f.to_dict().items()),0*x)
    A=[[cv(X(j,i))for i in (6,4,2)]for j in [7,9,11]]
    D=determinant(A)
    P=x**8+12*x**7+12*x**6+5*x**5+2*x**4+6*x**3+x*x+x+9
    assert D==x**6*(x-1)*P and D.total_degree()==15
    Z=[A[0][(i+1)%3]*A[1][(i+2)%3]-A[0][(i+2)%3]*A[1][(i+1)%3] for i in range(3)]
    assert all(f.gcd(P)==1 for f in Z+[4*Z[0]*Z[2]-Z[1]**2])
    for j in range(9,30,2):
        if j==19:continue
        for i in (4,2,0):
            g=X(7,6)*X(j,i)-X(7,i)*X(j,6)
            assert all(m[0]>=2 for m in g.monoms())
            if j==9 and i==4:assert red(g[2,4])==1
        for i in (2,0):
            U=determinant([[X(k,l) for l in (6,4,i)]for k in (7,9,j)])
            assert all(m[0]>=6 for m in U.monoms())
            if j==11 and i==2:assert red(U[6,9])==4
    assert red(X(7,6)(0,1))==2
    assert X(7,6)==-2*(h+z/25)
    assert [red(X(7,i)(1,1))for i in (4,2)]==[1,10]
    assert [red(X(9,i)(1,1))for i in (4,2)]==[6,12]
    assert all(val(X(j,6)(1,1))>=1 for j in (9,11,13,15,17))
    assert all(val(X(j,6).derivative(0)(1,1))>=1 for j in (9,11,13))
    V=[[red(X(j,6)(1,1)/13),red(X(j,4)(1,1)),red(X(j,2)(1,1))]for j in (9,11,13)]
    assert V==[[9,6,12],[1,1,12],[10,8,11]] and determinant(V)%13==8
    print('three-scale tail identities checked')
if __name__=='__main__':even_data();matrices();tails()

