"""Finite chart at the low endpoint. Characteristic 13 only.
u = h^13 + k^13. v = A(0) is the residue of A(y)/y.
"""
from flint import nmod_mpoly_ctx,ctx
from lastgate import forms
ctx.threads=1
if not __debug__:raise RuntimeError('keep assertions')
def inputs(b,c,d,e,f,v,h,u):
    O=b*0;I=O+1
    A=[I,O,b,c,d,e,f]+[v*h**i for i in range(26)]
    return [A[i]-(u*A[i-13]if i>=13 else O)+(h**13*(u-h**13)*A[i-26] if i>=26 else O) for i in range(33)]
def tests(b,c,f,v,h,u):
    return forms(inputs(b,c,b*b/4,b*c/2,f+c*c/4,v,h,u))
def chart():
    R=nmod_mpoly_ctx.get(tuple("tcbur"),13)
    t,c,b,u,r=R.gens()
    O=t*0;I=O+1
    v=c*t
    f=-b**3-7*c**2-(b+3)*t
    F,L,J,E,Q=tests(b,c,f,v,I,u)
    assert not F[9] and all(not F[i]%c for i in (17,21))
    X=F[17]//c;Y=F[18];P=F[21]//c
    assert P.derivative(3)==7*t and P.degrees()[3]==1
    den=7*t;num=-P.subs({'u':0})
    Z=F[25].subs({'u':0})*den+F[25].derivative(3)*num
    assert F[25].degrees()[3]<=1
    return R,(X,Y,Z),(num,den),F,L,J,E,Q
if __name__=='__main__':
    R,(X,Y,Z),q,*_=chart()
    for a in (X,Y,Z):print(len(a),a.degrees())
    for a in (Y,Z):
        p=X.resultant(a,0)
        print('projected',p.degrees(),len(p))
        print([(str(f)if len(f)<5 else(f.degrees(),len(f)),i) for f,i in p.factor()[1]])

def check_general():
    R=nmod_mpoly_ctx.get(tuple('bcdefvhu'),13)
    b,c,d,e,f,v,h,u=R.gens()
    P=inputs(b,c,d,e,f,v,h,u)
    F,L,J,E,Q=forms(P)
    assert F[9]==10*b**3*c+8*b*b*e+3*b*c*d+2*b*v+7*c**3+2*c*f+2*d*e+6*v*h**2
    assert F[17].derivative(7)==7*(d-b*b/4)
    assert F[18].derivative(7)==7*(e-b*c/2)
    assert F[21].derivative(7)==5*(d-b*b/4)**2+7*v*h
    assert all(t.degrees()[7]<=1 for t in [*F.values(),*L,*J])
    assert all(t.degrees()[7]<=2 for t in E+Q)
    T=nmod_mpoly_ctx.get(tuple('xb cdefvhk'.replace(' ','')),13)
    x,B,C,D,H,G,V,A,K=T.gens()
    M=x**6+B*x**4+C*x**3+D*x**2+H*x+G
    assert sum(q.compose(B,C,D,H,G,V,A,A**13+K**13)*x**(32-i) for i,q in enumerate(P))==(x-A)**12*(x-K)**13*((x-A)*M+V)
    print('shifted input and linear coefficients checked')
if __name__=='__main__':check_general()
