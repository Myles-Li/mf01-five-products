"""Direct polynomial checks of the transformations used in CENTER103."""
from math import comb
from flint import fmpq_mpoly_ctx,fmpq
from lastgate import forms
from last_local import middle
from square28 import coeff

def coordinates():
    R=fmpq_mpoly_ctx.get(('x','z','a','b','E','F','C','T'))
    x,z,a,b,E,F,C,T=R.gens();q=a/2;al=E/2
    y=x*x-z*z
    g=52*(z**3*C+z**4*F+z*z*T/2)/23
    D=-z*T-23*(g//z)/24
    H=sum(23*comb(11,i)*x**(2*i+1)*(-z*z)**(11-i)/(2*i+1)for i in range(12))
    assert H.derivative(0)==23*y**11
    P=y**16+a*y**15+b*y**14+C*y**13+D*y**12+x*(E*y**14+F*y**13+T*y**12)+g*H
    assert not P.derivative(0)%((x+z)**11*(x-z)**13)
    v=P.subs({'x':1,'z':1})-P.subs({'x':-1,'z':1})
    assert v==2*g.subs({'z':1})*H.subs({'x':1,'z':1})
    assert H.subs({'x':1,'z':1})
    P0=(x+z)**12*(x-z)**14*((x+z)*(y+q)+al)**2
    X=(x,z,a,q*q-2*z*al,E,2*q*al,al*al-2*z*q*al,-2*z*al**2)
    assert P.compose(*X)==P0 and not g.compose(*X)
    H=middle(12,selector=lambda v:forms(v)[0])
    A,B,e,c,f,h=H[9].context().gens();o=A*0
    assert H[18].compose(A,B,o,o,o,o)==-A*(A*A-4*B)*(715*A**6-4004*A**4*B+6160*A*A*B*B-2240*B**3)/32768
    assert (H[19]+7*H[17]).derivative(5)(*[0]*6)==fmpq(5632,4199)
    for k,Y in H.items():
        assert not Y.compose(8*A,B,-16*A,7*B*A,o,o)%A**2
        V=Y.compose(2*A,A*A-2*e,2*e,e*e-2*A*e,2*A*e,o)
        if k==9:assert V==e*(5*A**3+12*A*e-2*e**2)/16
        else:assert not V
    def at(m,i):
        return R.from_dict({(0,)+j[1:]:v for j,v in m.to_dict().items()if j[0]==i})
    # z=s, a=R, b=eta, E=Q
    s=z;r=s*a;u=s*s*b
    M=((x+1+r)**2+u)*(x*x-r*x+s*E-1)**2
    q=(at(M,4)+1)/2
    al=at(M,3)/2-2*(q-1)
    V=M-(x**3+x*x+(q-1)*x+q-1+al)**2
    B1=at(V,2);W=at(V,1)-2*B1;C1=V.subs({'x':-1})
    assert q==s*(E-a)+s*s*(b/2-a*a)
    assert al==s*s*(a*a+a*E-b)-s**3*a*b
    assert not B1%s**3 and not W%s**3 and not C1%s**4
    N=(x+1)**12*(x-1)**14*M
    f9=coeff([at(N,32-i)for i in range(1,10)],4,9)[-1]
    assert not f9%s**5
    R1=f9//s**5
    assert R1.derivative(2).subs({'a':0,'b':0})==-5*E**4/32
    assert R1.derivative(3).subs({'a':0,'b':0})==-E**3/32
    # The second ordinary point and the derivative along the square family.
    h9=coeff([at((x+1)**12*(x-1)**16*(x*x+2*x+b)**2,32-i)for i in range(1,10)],4,9)[-1]
    v=fmpq(37,5)
    assert not h9.subs({'b':v})
    assert int(h9.derivative(3)(0,0,0,v,0,0,0,0).p)%103
    print('coordinate weights, derivative, square family and chart slopes checked',flush=True)
if __name__=='__main__':coordinates()
