"""Proof arithmetic for (12,16), weight 84. An independent lower bound
on the dimension is obtained inside the ideal vanishing on all squares.
"""
import os,sys,subprocess
from math import comb
from flint import fmpq_poly,fmpq_mpoly_ctx,ctx
from layer_audit import write,analytic,coefficients
from square28 import coeff
from special_even import calc,N,special
from symmetric28 import verify
from verify28 import boundary
from local14 import weight
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
def check_cluster(j,L,Lo,I,Io,nroots,expected):
    b=32-4*j
    a=4*j-4
    # At M=x^4 the square part of f9 has order j+1.
    F=special(j)
    r,s,t,u=F[0].context().gens()
    y=[2*r,r*r+2*s,2*r*s,s*s]
    assert all(not f.compose(*y) for f in F[:4])
    assert min(weight(m,(1,2,3,4)) for m in F[4].compose(*y).monoms())==j+1
    stats,base,extra=calc(j,L)
    assert (stats[:4],base)==expected
    print(a,b,'cluster',stats[:4],base,'extra',extra,flush=True)
    assert L+Lo-2<=59
    # At M=x^2(x-z)^2, ordinary roots and residual ideals.
    z=fmpq_poly([0,1])
    f=coefficients({1:-z},2,9)
    g=sum((-1)**i*comb(b//4,i)*f[9-i] for i in range(b//4+1))
    h=g//z**(9-b//4)
    assert h*z**(9-b//4)==g and h.degree()==nroots
    assert h(1)*h(0)*h(2)!=0 and h.gcd(h.derivative()).degree()==0
    m=(a+2)//2
    k=coeff([r,r*r/4+s],2,m+2)
    f1=k[m+1]//s; f2=k[m+2]//s
    assert f1*s==k[m+1] and f2*s==k[m+2] and f1.gcd(f2).is_constant()
    D=(z**(m-1)-1)*(z**m-1)
    Y=(z-1)*(z**2-1)
    assert D%Y==0 and (D//Y).degree()==I
    n=int((D//Y)(1))
    cost=0
    for i in range(I+1):
        for l in range((I-i)//2+1):
            k=l+1
            B=max(0,Io+3-2*k)
            E=max(0,L+1-2*i-3*k)
            T=max(0,Lo+1-2*B-3*k)
            assert B+2*k>Io+2 and 2*i+3*k+E>L and 2*B+3*k+T>Lo
            cost=max(cost,2*i+3*k+2*B+E+T+nroots-1)
    assert cost<=59
    print(a,b,'ordinary',nroots,n,'cost',cost,flush=True)
    return extra+nroots*n
def main():
    os.makedirs('tmp',exist_ok=True)
    boundary()
    D=84
    full=N(D)-N(D-9)
    assert full==367
    fin=check_cluster(4,18,23,10,14,4,((383,515,355,160),44))
    fin+=check_cluster(5,23,18,14,10,3,((872,1123,800,323),66))
    assert fin==565
    # Powers of p1,p2 distinguish the directions at infinity.
    for k in range(25):
        if k<=22:assert D-3*k-6>=1
        if k%2==0:
            assert D-3*k>=2
            if k<=6:assert D-3*k-4-8>=2
        if k%4==0 and k<=12:assert D-5*k-4>=0
    inf=4*(191-23)+(verify(12,2)-13)+3*8+verify(12,0)
    print('square, finite, infinity, total',full,fin,inf,full+fin+inf,flush=True)
    assert full+fin+inf==1734
    path='tmp/12-16-79.txt'
    write(analytic(12,16),79,path)
    if '--global' in sys.argv:
        exe='tmp/balrank.exe' if sys.platform=='win32' else './tmp/balrank'
        out=subprocess.check_output([exe,path,'5','84'],text=True)
        print(out,flush=True)
        assert out.strip().endswith('weight 84 columns 455175 codimension at most 1734')
    else:print('global rank omitted')
if __name__=='__main__':main()
