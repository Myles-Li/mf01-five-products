"""The last sum 28 pair at threshold, (10,18)."""
from flint import fmpq_poly,fmpq_mpoly_ctx,ctx
from math import comb
from layer_audit import write,analytic,coefficients
from verify28 import boundary
from symmetric28 import verify
from cluster10 import calc,equations
from square28 import coeff
from local14 import weight
import sys,subprocess,os
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
def ordinary(a):
    b=28-a
    z=fmpq_poly([0,1])
    A=coefficients({1:-z},2,9)
    B=coefficients({1:-z**0},2,9)
    # (1-t)^(b/4) = ((1-t)^(b//4))*(1-t)^.5
    W=[sum((-1)**i*comb(b//4,i)*B[k-i] for i in range(min(k,b//4)+1)) for k in range(10)]
    F=sum(W[i]*A[9-i] for i in range(10))
    h=(z-1)**(b//4+2)
    G=F//h
    assert F==G*h and G.degree()==a//4+1 and G.gcd(G.derivative()).degree()==0
    assert G(0)*G(1)!=0
    R=fmpq_mpoly_ctx.get(('r','s'))
    r,s=R.gens()
    m=(a+2)//2
    f=coeff([r,r*r/4+s],2,m+2)
    u=f[-2]//s;v=f[-1]//s
    assert u*s==f[-2] and v*s==f[-1] and u.gcd(v).is_constant()
    H=((z**(m-1)-1)*(z**m-1))//((z-1)*(z**2-1))
    assert H.degree()==a-2 and H(1)==m*(m-1)//2
    cost=0
    for i in range(a-1):
        for k in range(1,(a-i)//2+1):
            B=max(0,b+1-2*k)
            E=max(0,22-i-2*k-B)
            assert B+2*k>b and i+2*k+B+E>21
            cost=max(cost,2*i+3*k+2*B+E+G.degree()-1)
    assert cost<=59
    print(a,b,'ordinary',G.degree(),H(1),'cost',cost,flush=True)
    return G.degree()*int(H(1))
def local(D):
    F=equations()
    r,s,u,v=F[0].context().gens()
    args=(r,r*r/4,u,u*u/4)
    assert all(not f.compose(*args) for f in F[:4])
    h=F[4].compose(*args)
    assert min(sum(t) for t in h.monoms())==4
    q,k,L,dims=calc(D)
    print('special',q,k,L,dims,flush=True)
    return L
def main():
    boundary()
    os.makedirs('tmp',exist_ok=True)
    from special_even import N
    base=N(84)-N(75)
    assert base==367
    n=ordinary(10)+ordinary(18)
    L=local(21)
    assert L==567
    assert n==270
    inf=4*(191-23)+(verify(10,2)-13)+3*8+verify(10,0)
    total=base+L+n+inf
    print('base, special, ordinary, infinity, total',base,L,n,inf,total,flush=True)
    assert total==2006
    path='tmp/10-18-79.txt'
    write(analytic(10,18),79,path)
    if '--global' in sys.argv:
        exe='tmp/balrank.exe' if sys.platform=='win32' else './tmp/balrank'
        out=subprocess.check_output([exe,path,'5','84'],text=True)
        print(out,flush=True)
        assert out.strip().endswith('weight 84 columns 455175 codimension at most 2006')
    else:print('global rank omitted')
if __name__=='__main__':main()
