"""No curve of distinct-value candidates for orders (13,13), p1 arbitrary."""
import sys,os,subprocess
from balance_section import *
from quartic_jets import W,initial,obstructions,homogeneous,fast,low
from quartic_full import chart as direct
from balanced_four import verify as special
from square28 import coeff
from local14 import weight,mons
from flint import fmpq
from math import comb
if not __debug__:raise RuntimeError('enable assertions')
def square():
    T=fmpq_mpoly_ctx.get(('c',));c,=T.gens()
    one=T.constant(1)
    s=7-c*c/2
    U=coeff([c,s],2,9)
    def binom(x,k):
        y=T.constant(1)
        for j in range(k):y=y*(x-j)/(j+1)
        return y
    F=sum((-1)**j*binom(one*7/2,j)*U[9-2*j] for j in range(5))
    assert F.degrees()==(9,) and F.gcd(F.derivative(0)).is_constant()
    assert not F(0) and F.gcd((s+1)**2-c*c).is_constant()
    assert F.gcd(16*c**4+(s*s-14*(c*c+2*s)+91)).is_constant()
    H=coeff([one,-one/2,c],2,9)[9]
    assert H.degrees()==(3,) and H(0) and H.gcd(H.derivative(0)).is_constant()
    assert H.gcd(16+one/4+2*c).is_constant()
    N=lambda d:sum(d-2*j+1 for j in range(d//2+1))
    assert N(27)-N(13)-N(12)==105
    K=715*16**6-4004*16**4*c+6160*16**2*c*c-2240*c**3
    assert K.gcd(K.derivative(0)*(c-120)*(c-64)*c).is_constant()
    # translated even chart: coefficient of h^3 in p'_9 after p'_7=0
    l=[one]
    for j in range(12):
        l=[sum(l[k-r]*v for r,v in enumerate((1,-2,1-c)) if 0<=k-r<len(l))for k in range(len(l)+2)]
    assert l[1]==-24 and l[3]+24*l[2]==4600-24*c
    G=coeff([one*0,one*10,c],2,9)[9]
    assert G(50)==0 and G.derivative(0)(50)
    print('six orbit types: simple roots, nonzero X, square and even jets checked',flush=True)

def local():
    assert fast(9)==direct(9)
    H=obstructions(30)
    assert list(map(low,H))==[5,9,13,30]
    K=H+[H[0].context().gens()[2]]
    assert all(homogeneous(K,d)==0 for d in (21,23,25))
    assert homogeneous(H,45)==6
    def num(i):return sum((weight(m,(2,1,3))+i)%4==1 for m in mons(17-i,(2,1,3)))
    assert [num(i)for i in (0,5,9,13,14)]==[72,34,15,5,3]
    assert num(0)-num(5)-num(9)-num(13)+num(14)==21
    print('quartic chart lower bound 21, high odd layers at most 6',flush=True)
    special()
    assert 3*105+4*64+28+3+2+21==625
    print('all local contributions: 625',flush=True)
def global_test(p=103):
    T,w,P=source()
    R,v,Q=inputs(13,13,(2,))
    F,L,j,e,l=forms(Q)
    ff,ll,jj,ee,hh=forms(P)
    for k,h in F.items():assert convert(h,k,v,T)==ff[k]
    for i,(h,g) in enumerate(zip((j,e,l),(jj,ee,hh))):
        for k,x,y in zip((10,11,13),h,g):assert convert(x,k+16*i,v,T)==y
    sec=section(97,p)
    for d in range(85,98,2):
        assert any(line.startswith(f'{d} dim_bound 0 ')for line in sec.splitlines())
    print('all odd section layers vanish from 85 on',flush=True)
    path=prepare(85,p)
    s=subprocess.check_output(['tmp/rect.exe',path+'.txt','6','89','1','234567',path+'.seed',path+'.bin'],text=True)
    print(s[s.index('rules'):],flush=True)
    assert all(f'saved rectangular map {i} 5422 -> 5422' in s for i in (0,3))
    v=subprocess.check_output(['tmp/rcc.exe',path+'.bin'],text=True)
    print(v,flush=True)
    assert 'full rank 5422 -> 5422' in v and 'rank 4797 left 625 ' in v
if __name__=='__main__':
    square()
    if '--only-global' not in sys.argv:local()
    if '--global' in sys.argv or '--only-global' in sys.argv:global_test()
    else:print('global computation omitted')
