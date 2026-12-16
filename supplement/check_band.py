"""Exact necessary conditions for 5 products. Python 3, python-flint 0.9.0."""
from math import comb
from functools import reduce
from flint import fmpq_mpoly_ctx, fmpq, ctx
ctx.threads = 1
if not __debug__:
    raise RuntimeError('Please enable assertions')

R = fmpq_mpoly_ctx.get(('u','t'))
u,t = R.gens()

def equations(a,b):
    """P(0)=0, P'(x)=32 x^(a-1)(x-1)^(b-1) Q(x), Q monic."""
    n = 33-a-b
    assert 0 <= n <= 2
    q = [R.constant(1),t,u][:n+1]
    def binomial(i):
        return (-1)**i*comb(b-1,i) if 0 <= i <= b-1 else 0
    p = [sum(q[i]*binomial(j-i) for i in range(n+1))*fmpq(32,32-j)
         for j in range(32)]
    assert p[0] == 1
    s = [p[0]]
    for j in range(1,20):
        s.append((p[j]-sum(s[i]*s[j-i] for i in range(1,j)))/2)
    return s[17:20], sum(p)

def gcd(fs):
    return reduce(lambda x,y: x.gcd(y), fs)

def exclude(a,b):
    eq,h = equations(a,b)
    if a+b >= 32:
        # No parameters, or only t. The gcd contains all common roots.
        g = gcd(eq)
        assert g and h % g == 0
        return str(g)
    f1,f2,f3 = eq
    assert all(f.degrees()[0]>0 for f in eq)
    r1 = f2.resultant(f1,0)
    r2 = f2.resultant(f3,0)
    g = r1.gcd(r2)
    assert g and g.degrees()[0] == 0
    _,factors = g.factor()
    details = []
    for l,m in factors:
        assert l.degrees() == (0,1)
        t0 = -l(0,0)/(l(0,1)-l(0,0))
        assert l(0,t0)==0
        v = gcd([f.subs({1:t0}) for f in eq])
        assert v and h.subs({1:t0}) % v == 0
        details.append(f"t={t0} (multiplicity {m}), gcd={v}")
    return ' | '.join(details) or "no root"

if __name__ == "__main__":
    # Covers every candidate with a+b>=31, a,b>=7 up to reflection.
    for k in [33,32,31]:
        for a in range(7,k//2+1):
            print((a,k-a),exclude(a,k-a),flush=True)
    kept = [(a*b,a,b) for a in range(1,17) for b in range(a,34-a)
            if a<=6 or a+b<=30]
    assert max(kept) == (225,15,15)
    print("Remaining numerical upper bound:",max(kept))
