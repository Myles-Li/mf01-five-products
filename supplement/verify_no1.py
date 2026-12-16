"""Reproduce all four sum-27 exclusions in the p1=0 hyperplane."""
from flint import fmpq_poly,fmpq,ctx
from layer_audit import coefficients
from no1 import special11,special12,special13,full
from no1_inf import ranks
from tail28 import K,K3
from math import comb
import sys,subprocess
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
def ordinary(a,b):
    A=a+a%2;B=b+b%2
    c=(B-A)//2
    x=fmpq_poly([0,1])
    C=(1+x)**(A//2)*(1-x)**(B//2)
    H=coefficients({i:C[i]+C[i-1]*c+(C[i-2]*x if i>=2 else 0) for i in range(1,10)},2,9)[9]
    if a==10:
        assert 8*H==5*x**4-270*x**3+3672*x**2-18258*x+30275
        assert not H.gcd(H.derivative()).degree() and H(c-1)*H(-1-c)
        return 40
    assert 16*H==(5*x-37)*(x-1)**3
    assert H(fmpq(37,5))==0
    return {11:7,12:9}[a]
def check():
    z=fmpq_poly([0,1])
    assert coefficients({2:1,3:z},2,9)[9]==z**3/16-5*z/32
    assert coefficients({2:1,4:z},2,18)[18]==K/65536
    assert K.gcd(K.derivative()).degree()==0 and K3(fmpq(1,4))!=0
    assert max(5*i+2*((23-5*i+1)//2) if 23>=5*i else 5*i for i in range(7))<=57
    assert max(5*i+5*((25-i+3)//4) for i in range(9))<=69
    for a in (10,11,12,13):
        b=27-a
        main=91 if a==12 else 79
        n=ordinary(a,b) if a<13 else 0
        if a==10:s=0
        if a==11:
            data=special11(22)
            assert data[:4]==(447,317,281,36)
            s=data[3]
        if a==12:
            data=special12(24)
            print('special12',data[:4],flush=True)
            s=data[3]
            assert data[:4]==(2315,1614,1482,132)
        if a==13:
            data,s,_=special13(18)
            assert data==(881,984,728,256) and s==186
            N=lambda k:sum(k-2*i+1 for i in range(k//2+1))
            assert N(39)-N(30)==164
            n=164
        r2=ranks(a,b,21,2)
        r4=ranks(a,b,11,0)
        assert r2==(22,66,19,47)
        assert r4==(18,12,7,5) if a==13 else r4==(18,12,8,4)
        inf=14+r2[-1]+r4[-1]+(6 if a!=13 else -11-3)
        print(a,b,'ordinary or even',n,'special',s,'infinity',inf,'total',n+s+inf,flush=True)
        if '--global' in sys.argv:
            out=full(a,main)
            print(out,flush=True)
            assert out.startswith('weight '+str(main)+' ') and out.endswith('codimension at most '+str(n+s+inf))
if __name__=='__main__':check()
