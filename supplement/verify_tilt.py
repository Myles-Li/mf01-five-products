"""The tilted (12,14) slice, with symbolic local lower bounds."""
from tilt12 import *
from centered_system import coeffs
from square28 import coeff
from local14 import weight,mons
from quartic_jets import fast
from flint import fmpq
from math import comb
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('enable assertions')
def finite():
    T=fmpq_mpoly_ctx.get(('b',));b,=T.gens()
    for s in [-1,1]:
        A,B=(14,14)if s<0 else(12,16)
        r=b*0+fmpq(3,2)+s
        t=coeffs(A//2+1,B//2+1,9)
        H=coeff([t[i]+r*t[i-1]+(b*t[i-2] if i>=2 else 0)for i in range(1,10)],2,9)[9]
        assert H.degrees()==(4,) and H.gcd(H.derivative(0)*(1+r+b)*(1-r+b)).is_constant()
    T=fmpq_mpoly_ctx.get(('r','d'));r,d=T.gens()
    for m in (7,8):
        h=coeff([2*r,r*r+d],2,m+2)
        assert h[-1]%d==0 and h[-2]%d==0
        assert (h[-1]//d).gcd(h[-2]//d).is_constant()
    print('finite ordinary roots and two coprime pairs checked',flush=True)
def boundary():
    T=fmpq_mpoly_ctx.get(('x','z','h','c','d'));x,z,h,c,d=T.gens()
    # h is the shift per unit Z; squared cubic coefficient = 1+13h.
    P=(x+(1-h)*z)**12*(x-(1+h)*z)**14*(x**3+(1+13*h)*z*x*x+c*x+d)**2
    def piece(i):
        return T.from_dict({(0,)+m[1:]:v for m,v in P.to_dict().items()if m[0]==32-i})
    assert piece(1)==0
    assert piece(2).derivative(3)==2 and piece(3).derivative(4)==2
    # On q3=0, q5 and q7 vanish mod z^3.
    D=d-piece(3)/2
    for j in (5,7):assert piece(j).compose(x,z,h,c,D)%(z**3)==0
    assert piece(7).subs({'z':0})==0
    # p9 coefficient on q6*z^3 in the shifted derivative.
    a=[sum(comb(11,i-j)*comb(13,j)*(1-h)**(i-j)*(-1-h)**j for j in range(i+1))for i in range(4)]
    c9=(a[3]-a[1]*a[2])*26/23
    assert c9.subs({'h':fmpq(1,32)})!=0
    K=715-4004*c+6160*c**2-2240*c**3
    assert K.gcd(K.derivative(3)*(4*c-1)).is_constant()
    F=coeff([x*0,c,d],2,9)[-1]
    assert F==d**3/16-5*c**3*d/32
    assert F.derivative(4).subs({'c':1,'d':0}) and F.derivative(4).subs({'c':10,'d':50})
    print('boundary equations, coefficient of q6*z^3 in q9:',c9,flush=True)
def small():
    from tail_lift import chart
    L,w=chart(12,False,19,True,True,0,1)
    L[2]-=3*L[1]/8
    def initial(h,d):
        assert min(weight(m,w) for m in h.monoms())==d
        return h.context().from_dict({m:c for m,c in h.to_dict().items() if weight(m,w)==d})
    G=[initial(h,d)for h,d in zip(L,(15,17,19))]
    assert G[0].gcd(G[1]).is_constant()
    print('small square: leading forms 15 and 17 are coprime',flush=True)
def quad():
    W=(1,1,2,3)
    def at(f,d):return f.context().from_dict({m:c for m,c in f.to_dict().items()if weight(m,W)==d})
    def low(f):return min((weight(m,W)for m in f.monoms()),default=999)
    (A,B,C,H),Q=fast(15,True)
    B+=3*A/4
    C+=B/4-5*A/16
    assert at(C,9)%at(A,5)==0
    C-=A*(at(C,9)//at(A,5))
    assert list(map(low,[A,B,C]))==[5,9,13] and not H
    T=A.context();z,h,u,v=T.gens()
    assert at(A,5).compose(z,z/32,u,v)
    N=lambda i:sum((weight(t,(1,2,3))+i)%4==3 for t in mons(15-i,(1,2,3)))
    assert [N(i) for i in (0,5,9,13,14)]==[54,23,9,2,1]
    print('quartic chart with free shift: 21 before subtracting 4',flush=True)
def numbers(k=4504):
    D=83+4*k
    def H(w,d):
        N=[1]+[0]*d
        for j in w:
            for i in range(j,d+1):N[i]+=N[i-j]
        return N[d]
    sq=H((1,2,3),D)-H((1,2,3),D-9)
    even=H((2,4,6),D-1)-H((2,4,6),D-19)
    assert (sq,even)==(122+6*k,59+3*k)
    w=(1,2,3)
    def M(i):return sum((weight(m,w)+i)%2 for m in mons(41-i,w))
    assert M(0)==1260
    assert sum(M(i) for i in (15,17,19))==924
    assert sum(M(i) for i in (32,34,36))==55
    assert 1260-924+55==391
    total=sq+even-1+4*(21+28)+182+350+17+6
    assert total==931+9*k
    print('weight',D,'square',sq,'even',even,'total',total,flush=True)
def verify_global(cached=False):
    p=79
    s=section(p=p,pair=True)
    for d in range(75,88,2):assert f'{d} dim_bound 0 ' in s
    s=section(p=p)
    assert '87 dim_bound 9 ' in s
    if not cached:
        z=transfer(1,p)
        assert 'full rank 5435 -> 5444' in z and 'rank 4504 left 931' in z
    else:print('tail section tested, no transfer')
if __name__=='__main__':
    finite();boundary();small();quad();numbers()
    if '--global' in sys.argv:verify_global()
    elif '--section' in sys.argv:verify_global(True)
    else:print('modular transfer omitted')
