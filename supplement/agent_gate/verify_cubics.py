"""Check the cubic reduction of the ordinary 180 last gate over F_13.
Run from MF-01 with tmp/deps and the parent directory on sys.path.
Polynomial coefficients are ascending powers of X (r or u, as noted).
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flint import nmod_poly
from audit_ordinary180_quintic import params, chi, mul, root, cf, conv, inv
from audit_ordinary27_quad import product, difference, root as direct_root, proj
if not __debug__:
    raise RuntimeError("enable assertions")
p = 13
X = nmod_poly([0, 1], p)
one = X**0
def det(a, b):
    return a[0]*b[1] - a[1]*b[0]
def direct(W, v):
    """Construct P, including gamma. Take both roots at infinity and divide."""
    E = product(W[::-1], [(-v) % p] + [0]*12 + [1])
    P = [0]*12 + E
    S = direct_root(P)
    G = difference(product(S, S), P)
    gamma = -G[13] % p
    if not gamma:
        return
    P[13] = (P[13]-gamma) % p
    S = direct_root(P)
    B = direct_root(S)
    J = difference(product(B, B), S)
    G = difference(product(S, S), P)
    assert not any(J[7:]) and not any(G[13:])
    E, L = G[:], [0]*5
    for i in range(4, 0, -1):
        L[i] = E[8+i]
        E = difference(E, [0]*i + [(L[i]*h) % p for h in B])
    assert (2*L[3] - L[4]*B[7]) % p == 0
    assert (E[7] - E[8]*B[7]) % p == 0
    assert not any(E[9:])
    r = L[4]*inv(gamma) % p
    j = proj(J, B)
    b = [v*inv(gamma) % p for v in proj(E, B)]
    Q = [v*inv(gamma**2) % p for v in proj(product(L, L), B)]
    return gamma, r, j, b, Q

def sample():
    """Use the three old projected relations only to find small test data."""
    from ordinary180_five import projected
    d9, num, C, index, rows = projected()
    def visit(fs, fixed):
        if len(fixed) == 5:
            for z in range(p):
                if all(not f(0,0,0,0,0,z,0,0) for f in fs):
                    yield fixed + [z]
            return
        for val in (range(p) if fixed else [1]):
            if len(fixed) == 1 and (8 + 2*val) % p == 0:
                continue
            yield from visit([f.subs({len(fixed): val}) for f in fs], fixed + [val])
    for a in visit(rows, []):
        def ev(f, h=0):
            return int(f(*a,h,0))
        if not ev(C):
            continue
        h = ev(num)*inv(ev(d9)) % p
        v = -ev(index,h)*inv(ev(C)) % p
        if h and v:
            yield [1] + a + [h], v

def recovered(W, r):
    """y^15 replaces vr/2, with H^0 through y^18 only."""
    H = root(W,18)
    B = root(H,8)
    c = B[1]*7 % p
    alpha = (B[1]+c) % p
    D = params(H,B,r)
    F = chi(H,B,D)
    R = mul(B,D,6) + [0]
    # At step n compute T(R) with R_n=0. T(0)=(6-y*d/dy)W.
    for n in range(8,19):
        Z = [1] + [-x for x in R[1:]]
        yR = [i*x for i,x in enumerate(R)]
        M = [(6-i)*x for i,x in enumerate(W)]
        t = conv(M,Z,n)-conv(W,yR,n)
        R.append((t-conv(H,F,n))*inv(n-7) % p)
    assert R[2] == alpha*r % p
    d = R[15]*inv(alpha) % p
    shift = (d - R[14])*inv(W[7]) % p
    vpart = [R[13+i] for i in range(2,6)]
    corr = [(R[i]+shift*cf(W,i-7)) % p for i in range(11)]
    s,t = D[3:5]
    pp = (B[2]-c*c)*7 % p
    bb = (B[3]*7-c*pp) % p
    a = [(s-r*pp) % p, (t-r*bb+c*(s-r*pp)) % p]
    tail = difference(corr, product(B,D))
    b = [tail[7],tail[8],(tail[10]-c*tail[9]) % p]
    J = difference(product(B,B), H)
    j = [J[10],J[11],(J[13]-c*J[12]) % p]
    q = (2*s*t-c*s*s-2*r*c*c*t-r*r*(B[5]-c*B[4])) % p
    return d, j, a, b, q, vpart, R[2:6]

def pencil(W):
    rows = [recovered(W,i) for i in range(3)]
    def affine(a,b):
        return a*one+(b-a)*X
    def affvec(k):
        return [affine(x,y) for x,y in zip(rows[0][k],rows[1][k])]
    d = affine(rows[0][0],rows[1][0])
    j = [i*one for i in rows[0][1]]
    A,b = affvec(2),affvec(3)
    q0,q1,q2 = [r[4] for r in rows]
    q = affine(q0,q1) + (q2+q0-2*q1)*7*X*(X-1)
    return d,j,A,b,q

def evaluate(f0,r):
    return [int(f(r)) for f in f0]
def coeff(f0,i):
    return [int(f[i]) for f in f0]
def equations(d,j,A,b,q):
    # X is u for P,D,U. For every remaining row X is r.
    P = [7*j[i] - int(b[i][1])*X + int(A[i][1])*X**2 for i in range(2)]
    B = [int(A[i][0])*X - int(b[i][0]) for i in range(2)]
    U = det(P,B)
    x,h,y = det(j,b), det(j,A), det(b,A)
    V = 2*x*y-X*h*h
    m = X*j[2]+d
    T = x*q + 2*m*y - 2*X*b[2]*h
    n = X*j[0]*b[2]-m*b[0]
    k = j[0]*q-2*m*A[0]
    l = b[0]*q-2*X*A[0]*b[2]
    L = X*k*k - 4*n*l
    assert max(U.degree(),V.degree(),T.degree()) <= 3 and L.degree() <= 5
    return U,P,B,V,T,L
def has_solution(j,b,Q):
    # Compute the monic gcd of the three quadratics in tau over F_13.
    fs = [4*j[i]*X**2-4*b[i]*X+Q[i] for i in range(3)]
    return fs[0].gcd(fs[1]).gcd(fs[2]).degree() > 0
def exceptional():
    # j, b and A parallel in the first two entries. Test both outcomes,
    # including a common root existing only over a quadratic extension.
    j,A,b = [one,0*one,0*one],[one,0*one],[0*one]*3
    for q in (0,1):
        U,P,B,V,T,L = equations(0*one,j,A,b,q*one)
        assert not V and not T and bool(L(1)) == bool(q)
        assert has_solution([1,0,0],[0,0,0],[2,0,q]) == (q==0)
        if not q:
            assert not (4*X**2+2).roots()
    # At u=1 the two linear coefficients and both constant terms vanish.
    U,P,B,V,T,L = equations(0*one,j,[one,X],[one+7*X,X,0*one],0*one)
    assert not U(1) and not any(evaluate(P+B,1))
    assert has_solution([1,0,0],[8,1,0],[2,2,0])
    # A genuine high system example failing the two endpoint equations.
    W,v = [1,1,2,4,11,7,9,8],7
    gamma,r,j,b,Q = direct(W,v)
    assert (gamma,r,j,b,Q) == (5,10,[1,2,11],[4,1,1],[4,12,11])
    assert all((4*11**2*j[i]-4*11*b[i]+Q[i])%p==0 for i in range(3))
    U,P,B,V,T,L = equations(*pencil(W))
    assert (U,V,T)==(8*X**3+8*X+2,11*X**3+11*X**2+10*X+7,2*X**3+10*X+6)
    assert not U(4) and not V(r) and not T(r)
    print("Parallel, linear-row and endpoint fixtures OK")
def test():
    exceptional()
    from collections import Counter
    counts = Counter()
    fixtures = {}
    for W,v in sample():
        counts["six"]+=1
        g = direct(W,v)
        if g is None:
            counts["gamma=0"]+=1
            continue
        gamma, rr, jj, bb, QQ = g
        try:
            pen = pencil(W)
        except ValueError:
            counts["delta6=0"]+=1
            continue
        d,j,A,b,q = pen
        U,P,B,V,T,L = equations(*pen)
        assert int(d(rr)) == 7*v*rr % p
        assert evaluate(j,rr) == [jj[0],jj[1],(jj[2]-7*v)%p]
        assert evaluate(b,rr) == bb
        assert [(2*rr*a)%p for a in evaluate(A,rr)]+[int(q(rr))] == QQ
        rv = recovered(W,rr)
        assert rv[5] == [v*x*7%p for x in rv[6]]
        counts['checked_direct'] += 1
        if rr and jj[0] and any(QQ[:2]) and has_solution(jj,bb,QQ):
            counts["gate_pass"] += 1
            z = v
            g0 = gamma*inv(v)%p
            poly = W[::-1]
            high1 = (sum(x*z**i for i,x in enumerate(poly))-g0*z)%p
            high2 = (sum(i*x*z**(i-1) for i,x in enumerate(poly) if i)-g0)%p
            if not (high1 or high2):
                counts["endpoint_pass"] += 1
            print("high+gate", W, v, "gamma,r", gamma, rr, "endpoint residues", high1,high2)
        if not j[0]:
            continue
        counts[f"degU={U.degree()}"] += 1
        for r in range(1,p):
            av,bv = evaluate(A,r),evaluate(b,r)
            if not any(av):
                continue
            jv = evaluate(j,r)
            jv[2] = (jv[2] + int(d(r))*inv(r))%p
            Qv = [2*r*a%p for a in av]+[int(q(r))]
            x = det(jv,bv)%p
            regular = x != 0
            if regular:
                ok = not V(r) and not T(r)
            else:
                ok = not V(r) and not L(r)
                if not V(r):
                    counts["parallel"]+=1
            assert ok == has_solution(jv,bv,Qv)
            counts["gcd_checks"] += 1
            if ok:
                counts["sol_regular" if regular else "sol_parallel"] += 1
            for tau in range(1,p):
                lam = inv(2*tau)
                u = r*lam%p
                p0,b0 = evaluate(P,u),evaluate(B,u)
                raw = [(4*tau*tau*jv[i]-4*tau*bv[i]+Qv[i])%p for i in range(2)]
                assert raw == [(8*tau*tau*(p0[i]+lam*b0[i]))%p for i in range(2)]
                if not any(raw):
                    assert not U(u)
                    counts["u_hits"] += 1
                    if not any(b0):
                        counts["lost_if_divide"] += 1
                        fixtures.setdefault("u_exception",(W,v,r,u))
    print("Counts",dict(counts))
    print("Degenerate examples",fixtures)
    assert counts["checked_direct"]==109 and counts["gcd_checks"]==1205
    assert counts["gate_pass"]==1 and not counts["endpoint_pass"]
if __name__ == "__main__":
    test()
