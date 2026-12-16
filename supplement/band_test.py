"""Investigate the first three necessary conditions by exact elimination."""
from math import comb
from sympy.polys.rings import ring
from sympy import QQ, ZZ
from functools import reduce

def data(a, b):
    n = 33 - a - b
    R, t, u = ring("t,u", QQ)
    q = [R.one, t, u][:n+1]
    def coeff(j):
        return (-1)**j * comb(b-1, j) if 0 <= j <= b-1 else 0
    # P'(x)=32*x^(a-1)*(x-1)^(b-1)*Q(x), Q monic. P(0)=0.
    p = [sum((coeff(j-i)*z for i,z in enumerate(q)),R.zero)*QQ(32,32-j)
         for j in range(32)]
    assert p[0] == 1
    s = [R.one]
    for j in range(1,20):
        s.append((p[j] - sum((s[k]*s[j-k] for k in range(1,j)),R.zero))/2)
    def primitive(y):
        return y.clear_denoms()[1].set_ring(ring("u,t", ZZ)[0]).primitive()[1]
    return [primitive(s[i]) for i in (17,18,19)], primitive(sum(p))

def test(a,b):
    f, h = data(a,b)
    if a+b==33:
        assert any(f)
        return 'constant'
    if a+b==32:
        g=reduce(lambda x,y:x.gcd(y),f)
        return g,(h%g)
    r1=f[1].resultant(f[0])
    r2=f[1].resultant(f[2])
    g=r1.gcd(r2).primitive()[1]
    return r1.degree(),r2.degree(),g

if __name__=='__main__':
    for k in range(33,30,-1):
        for a in range(7,k//2+1):
            print(a,k-a,test(a,k-a),flush=True)
