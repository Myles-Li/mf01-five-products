"""Reproduce the sum-28 odd case. Exact linear algebra only."""
import os,sys,subprocess
from math import comb
from flint import fmpq,fmpq_poly,ctx
from tail28 import K,K3,deriv,z,det
from layer_audit import coefficients,analytic,write
from square28 import sparse_local,eqs
from symmetric28 import verify
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1

def boundary():
    assert coefficients({1:1,2:z},2,9)[9]*65536==K
    assert coefficients({2:1,4:z},2,18)[18]*65536==K
    assert K.gcd(K.derivative()).degree()==0 and K(0) and K3(fmpq(1,4))
    for j in (1,3,4):
        assert deriv(1,z,j)[18]==(-2*coefficients({2:1,4:z},2,18)[18].derivative() if j==4 else 0)
    minor=det([[deriv(1,z,i)[j] for j in (9,17)] for i in (1,3)])
    assert minor.gcd(K3).degree()==0
    assert comb(24,2)-sum(comb(24-i,2) for i in (15,16,17))==191
    assert sum(range(1,8,2))-(2+4+2)==8
    # Interpolation budgets in the full truncated spaces.
    for k in range(25):
        if k<=22:assert 80-3*k-6>=1
        if k%2==0:
            n=4 if k<=6 else 1
            assert 80-3*k-4*(n-1)>=2
        if k%4==0 and k<=12:assert 80-5*k>=0
    print("root polynomial and odd tangent determinant verified",flush=True)

def finite(a,D,cap=55):
    b=28-a
    A,B=a+3,b+1
    M,N=(a+1)//2+1,(b+1)//2+1
    assert a%4==1 and b%4==3
    part=coefficients({1:-z},2,9)
    F=sum((-1)**i*comb(B//4,i)*part[9-i] for i in range(B//4+1))
    c=9-B//4
    G=F//(z**c)
    assert F==G*z**c and G.degree()==B//4 and G(0)*G(1) and G.gcd(G.derivative()).degree()==0
    count=M*N*G.degree()
    L=sparse_local(eqs(A),D)
    print('finite',a,b,'special',L[:4],'ordinary',count,flush=True)
    assert 2*D<=cap
    assert max(3*k+max(0,D+1-k)+G.degree()-1 for k in range(M+N-1))<=cap
    return L[3]+count

def check(a,D,expected,p=79,layer=80):
    b=28-a
    assert layer in (80,84)
    c=finite(a,D,layer-25)
    total=c+4*191+3*8+verify(a,2)+verify(a,0)
    assert total==expected
    print('independent conditions',total,flush=True)
    path='tmp/{}-{}-{}.txt'.format(a,b,p)
    os.makedirs('tmp',exist_ok=True)
    write(analytic(a,b),p,path)
    print("six forms checked and written",path,flush=True)
    if '--global' in sys.argv:
        exe='tmp/border_rank.exe' if sys.platform=='win32' else './tmp/border_rank'
        res=subprocess.check_output([exe,path,'5',str(layer)],text=True)
        print(res,flush=True)
        ncols={80:364275,84:455175}[layer]
        assert res.strip().endswith(f'weight {layer} columns {ncols} codimension at most {expected}')
    else:print('global rank calculation omitted')
if __name__=='__main__':
    boundary()
    if '--13' in sys.argv:
        check(13,20,1704)
    elif '--17' in sys.argv:
        check(17,23,1801,layer=84)
    else:
        check(9,19,1558)

