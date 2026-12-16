"""Exact c-coordinate test in a given prime-field base. Remaining roots can be in extensions."""
from univariate180 import *
from lastgate import forms
from flint import nmod_poly
from math import comb
from itertools import combinations
from frob_square import determinant
T,F,U,N,allr=cleared()
X=nmod_poly([0,1],13)
def specialize(z,a,b,delta,g,verbose=False):
    assert z%13 and g%13
    def ev(u):
        h=nmod_poly([],13)
        for m,k in u.subs({0:z,1:a,2:b,4:delta,6:g}).to_dict().items():
            assert not m[5]
            h[m[3]]=k
        return h
    ps=[ev(f)for f in allr]
    assert ps[1].degree()==10
    b0=ps[1]
    for f in ps:
        b0=b0.gcd(f)
        if b0.degree()==0:return 0,0,b0
    h=ev(U);nu=ev(N)
    f=b0//b0.gcd((h*nu)**10)
    if not f.degree():return 0,0,f
    assert f.degree()<=5
    unit,F1,F2=h.xgcd(f)
    assert unit==1
    e=nu*F1%f
    O=X*0
    Q=[O+1,O+a,O+b,X,O,O]
    p=[(O+sum(t*comb(15,i-j)*(-z)**(i-j)for j,t in enumerate(Q)if 0<=i-j<=15))for i in range(33)]
    d=(delta-root(p,4)[4])*2%f
    Q[4]=d;Q[5]=e
    p=[(O+sum(t*comb(15,i-j)*(-z)**(i-j)for j,t in enumerate(Q)if 0<=i-j<=15))for i in range(33)]
    p[6]+=g;p[19]-=2*g*z**13
    assert not (root(p,4)[4]-delta)%f
    F,L,J,E,Q=forms(p)
    assert all(not r%f for r in F.values())
    matrix=[]
    for j,e2,q in zip(J,E,Q):
        v=[4*j%f,-4*e2%f,q%f]
        matrix.extend([[*v,O],[O,*v]])
    ell=f
    for rows in combinations(matrix,4):
        ell=ell.gcd(determinant(list(rows)))
    if verbose: print('data',f,ell,d,e,L[0]%f)
    return f.degree(),ell.degree(),ell
pt=(1,7,5,2,1,6,2)
_,_,_,_,_,_,p=data_gen(1)
delta=int(root(p,4)[4](*pt))
if __name__=='__main__':
 for s in range(1,13):
    deg,last,p=specialize(s,7*s%13,5*s*s%13,delta*s**4%13,2*s**6%13,s==1)
    assert (deg,last)==(1,0)
 print('12 rescalings OK')
