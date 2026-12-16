"""Exact independent tests for uniform separation of four-product jets.
Only SymPy over Q. The variable u is the reciprocal leading coefficient.
"""
import sympy as s
if not __debug__:raise RuntimeError("enable assertions")
x,u,h=s.symbols('x u h')
def hermite(a,b):
    H=s.integrate((1+x)**(a-1)*(1-x)**(b-1),x)
    H=s.expand(2*(H-H.subs(x,-1))/(H.subs(x,1)-H.subs(x,-1))-1)
    assert s.degree(H,x)==a+b-1
    assert not s.rem(H+1,(x+1)**a,x) and not s.rem(H-1,(x-1)**b,x)
    return H
def equations(P):
    S=[s.Integer(1)]
    assert P.coeff(x,16)==1
    for j in range(1,10):
        S.append(s.expand((P.coeff(x,16-j)-sum(S[i]*S[j-i]for i in range(1,j)))/2))
    E=s.expand(P-(sum(S[i]*x**(8-i) for i in range(9))+h/2)**2)
    q=S[1]/2
    assert E.coeff(x,8)==-h and not s.expand(E.coeff(x,7)+2*q*h-2*S[9])
    l=-(E.coeff(x,6)+q**2*h);r=-E.coeff(x,5)-q*l
    F=s.Poly(4*h*(q*E.coeff(x,4)-E.coeff(x,3))+4*q**2*h*r+q*l*l-2*l*r,h)
    assert F.degree()<=2
    return s.Poly(S[9],u,domain=s.QQ),F
def main():
    H=hermite(6,11)
    G,_=equations(s.expand(H/H.coeff(x,16)))
    assert G.as_expr()==s.Rational(138260807680,163157917923)
    print('(6,11) obstruction',G.as_expr())
    P=s.expand((x*x-1)**8+u*hermite(8,8))
    G,_=equations(P)
    assert G.eval(0)==0 and G.diff().eval(0)==-s.Rational(5,32)
    assert G.exquo(s.Poly(u,u,domain=s.QQ)).count_roots(-s.oo,s.oo)==0
    print('(8,8) only zero at u=0, derivative',G.diff().eval(0))
    P=s.expand((1+x)**7*(x-1)**9+u*hermite(7,9))
    G,F=equations(P)
    assert G.eval(0)==-s.Rational(35,128)
    A=s.Rational(95612498,10**7);B=A+s.Rational(1,10**7)
    assert G.count_roots(-s.oo,s.oo)==G.count_roots(A,B)==1
    assert G.eval(A)*G.eval(B)<0
    assert F.degree()==2
    for f in F.all_coeffs():
        q=s.Poly(f,u,domain=s.QQ)
        assert not q.count_roots(A,B) and q.eval(A)>0 and q.eval(B)>0
    print('(7,9) unique root inside',A,B,'three coefficients strictly positive')
if __name__=='__main__':main()
