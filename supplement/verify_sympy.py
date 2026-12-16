"""Independent audit: centred endpoints, logarithmic derivative, integer interpolation.

Run python -B verify_sympy.py with SymPy and without python-flint.
All numerical claims are exact. No rounding or numerical root decisions.
"""
from math import comb, factorial
from functools import reduce
from sympy import QQ, ZZ, Poly, Symbol, isprime
from sympy.polys.rings import ring
from sympy.polys.euclidtools import dup_resultant

if not __debug__:
    raise RuntimeError("Assertions are required")

R, T, U = ring("T,U",QQ)
one = R.one
x = Symbol("x")
prime = 1000000007
assert isprime(prime)

def build(a,b):
    # P'(z) over the endpoints -1 and 1. The leading coefficient is 32.
    n = 33-a-b
    A, B = a+a%2, b+b%2
    offset = QQ(B-A,32) + (A-a) - (B-b)
    q = [one,T+offset,U][:n+1]
    binom = [sum((-1)**j * comb(b-1,j)*comb(a-1,k-j)
                 for j in range(k+1)) for k in range(a+b-1)]
    p = [sum(q[i]*binom[k-i] for i in range(n+1) if 0<=k-i<len(binom))
         * QQ(32,32-k) for k in range(32)]
    assert p[0]==1
    # 2 P S' = P' S, P reversed and S = sqrt(P), both constant term 1.
    s = [one]
    for k in range(1,17):
        s.append(sum((3*j-2*k)*p[j]*s[k-j] for j in range(1,k+1))/(2*k))
    residual = [sum(s[i]*s[k-i] for i in range(k-16,17))-p[k]
                for k in range(17,20)]
    # P(1) - P(-1) is twice this quantity.
    return residual, sum(p[1::2])

def rows(f):
    f = f.clear_denoms()[1].primitive()[1]
    m = int(f.degree(1))
    return [[int(f.get((i,j),0)) for i in range(int(f.degree(0))+1)]
            for j in range(m,-1,-1)]

def val(a,t):
    y=0
    for z in reversed(a):
        y=y*t+z
    return y

def projection(f,g,k,l):
    # In the coefficient of U^j the T-degree is at most k-2j or l-2j.
    m,n = len(f)-1,len(g)-1
    assert all(all(z==0 or i+2*j<=k for i,z in enumerate(row))
               for j,row in enumerate(reversed(f)))
    assert all(all(z==0 or i+2*j<=l for i,z in enumerate(row))
               for j,row in enumerate(reversed(g)))
    D = n*k+m*l-2*m*n
    # Each term of the resultant is homogeneous of weight m*n in U-indices.
    # One leading coefficient is constant and nonzero for the pivot.
    assert any(f[0]) and not any(f[0][1:])
    values=[]
    for i in range(D+1):
        F,G = [[val(row,i) for row in a] for a in (f,g)]
        # Adjust for a drop in degree of the second input at this node.
        lost=0
        while G and G[0]==0:
            G.pop(0)
            lost+=1
        values.append(F[0]**lost * dup_resultant(F,G,ZZ) if G else 0)
    # Reconstruct D! times the integer polynomial from its forward differences.
    coeffs=[0]*(D+1)
    falling=[1]
    scale=factorial(D)
    for j in range(D+1):
        c=values[0]*scale
        for i,w in enumerate(falling):
            coeffs[i]+=c*w
        values=[v-u for u,v in zip(values,values[1:])]
        falling=[a-j*b for a,b in zip([0]+falling,falling+[0])]
        scale //= j+1
    while coeffs and coeffs[-1]==0:
        coeffs.pop()
    assert coeffs and coeffs[-1]%prime
    return coeffs

def audit(a,b):
    f,delta=build(a,b)
    if a+b==33:
        assert any(f)
        return
    if a+b==32:
        g=reduce(lambda x,y:x.gcd(y), f)
        assert g and delta%g==0
        return
    F,G,H=map(rows,f)
    r1=projection(G,F,18,17)
    r2=projection(G,H,18,19)
    def strip(a):
        j=next(k for k,c in enumerate(a) if c)
        return Poly.from_list([c%prime for c in reversed(a[j:])],x,modulus=prime),j
    p1,m1=strip(r1)
    p2,m2=strip(r2)
    assert p1.gcd(p2).degree()==0
    # Since the degrees survive reduction, all common roots had T=0.
    g=reduce(lambda x,y:x.gcd(y),[v.evaluate(0,QQ(0)) for v in f])
    assert g and delta.evaluate(0,QQ(0))%g==0
    print((a,b), 'projection degrees',len(r1)-1,len(r2)-1,
          'orders',m1,m2,'specialized gcd',g,flush=True)

if __name__=="__main__":
    for k in [33,32,31]:
        for i in range(7,k//2+1):
            audit(i,k-i)
    print("Independent verification passed for all 29 pairs.")
