"""Direct forms for the three additional 176 consequences."""
from cut176 import *

def primitive():
    alpha=3*(3*e-z*d)*h[15]-6*z*e*h[14]
    A23=g*fn[3]-delta*alpha
    gamma=g*z**13
    b0=2*gamma*sum((3-i)*h[i]*V[7-i]for i in range(6))
    c0=-2*z**3*e*h[16]+4*gamma*h[5]
    k0=2*g*z**3*sum((3-i)*h[i]*z**(15-i) for i in range(6,16))
    k1=2*g*z**3*sum((3-i)*h[i]*z**(15-i)*(15-i) for i in range(6,16))
    E=z*z*(b0+c0*V[2])+V[4]*(k1-11*k0+c0)+z*V[3]*(12*k0-k1-2*c0)
    assert not E%(z**3)
    A25=11*(E//(z**3))
    phi=j[0]*eta[1]-j[1]*eta[0]
    assert [degree(u) for u in (A23,A25,phi)]==[23,25,37]
    return A23,A25,phi
if __name__=='__main__':
    from extra176 import extras
    X=extras()
    A23,A25,phi=primitive()
    assert X[28]==A23 and X[9]==A25
    print('Direct 23 and 25 forms verified.')
