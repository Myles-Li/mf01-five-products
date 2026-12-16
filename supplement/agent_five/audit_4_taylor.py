"""Pure rational certificates for FOUR_TAYLOR.md. Python 3, no dependencies."""
from fractions import Fraction as Q
from math import comb


# Polynomials in the free derivative root s, in ascending coefficient order.
def add(*terms):
    out = [Q(0)] * max([1] + [len(q) for q in terms])
    for q in terms:
        for i, v in enumerate(q):
            out[i] += v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def scale(a, q):
    return add([v * a for v in q])


def mul(f, g):
    out = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] += a * b
    return add(out)


def polynomial_power(g, n):
    out = [Q(1)]
    for _ in range(n):
        out = mul(out, g)
    return out


def chart(f, l, r, weighted):
    """Bound f(s)/(1+s)^d, or f(s) on finite interval, by homogenizing."""
    degree = len(f) - 1
    num = [l, r if r is not None else 1]
    den = [1, 1 if r is not None else 0]
    w = add(num, den) if weighted else den
    h = add(*(scale(v, mul(polynomial_power(num, i),
                           polynomial_power(den, degree - i)))
              for i, v in enumerate(f)))
    k = polynomial_power(w, degree)
    assert len(k) == degree + 1 and all(a > 0 for a in k)
    return [(h[i] if i < len(h) else Q(0)) / a for i, a in enumerate(k)]


def input_poly(a, b, center=False):
    """Return [x^(16-i)]P_s for i=0,...,13. No constant term needed."""
    roots = [[-1]] * (a - 1) + [[1]] * (b - 1)
    if a + b == 16:
        roots.append([0, 1])
    assert len(roots) == 15
    shift = scale(-Q(1, 15), add(*roots)) if center else [0]
    derivative = [[Q(16)]]
    for r in roots:
        neg = scale(-1, add(r, shift))
        derivative = [add(u, mul(v, neg))
                      for u, v in zip(derivative + [[0]], [[0]] + derivative)]
    return [scale(Q(1, 16 - i), q) for i, q in enumerate(derivative[:14])]


def square_root(p):
    b = [[Q(1)]]
    for i in range(1, 10):
        v = add(*(mul(b[j], b[i-j]) for j in range(1, i)))
        b.append(scale(Q(1, 2), add(p[i], scale(-1, v))))
    return b


def first_condition():
    f = square_root(input_poly(6, 11))[9]
    assert f == [Q(138260807680, 163157917923)] and f[0] > Q(1, 2)
    print("(6,11):", f[0])
    for a in (7, 8):
        v = square_root(input_poly(a, 16-a))[9]
        assert len(v) == 10
        if a == 8:
            assert not any(v[::2])
            assert v[1] == -Q(1024, 1287)
            v = v[1:]  # remove s, leaving an even polynomial
        bound = Q(1, 2**21)
        for left, right in [(0, 1), (1, 2), (2, None)]:
            assert max(chart(v, left, right, True)) < -bound
        if a == 7:
            assert sum(c * Q(-1, 8)**i for i, c in enumerate(v)) == -Q(35, 128)
            neg = [c * (-1)**i for i, c in enumerate(v)]
            assert max(chart(neg, 0, Q(1767, 1000), True)) < -bound
            assert min(chart(neg, Q(1769, 1000), None, True)) > bound
        print((a, 16-a), "homogeneous sign bounds PASS")


def fourth_condition():
    p = input_poly(7, 9, center=True)
    b = square_root(p)[:9]
    assert b[1] == [0]
    # Laurent coefficient is invariant under translation.
    assert square_root(p)[9] == square_root(input_poly(7, 9))[9]

    def B(i):
        return b[8-i]

    def J(i):
        return add(scale(-1, p[16-i]), *(mul(B(j), B(i-j)) for j in range(i+1)))

    def bounds(f):
        return chart(f, -Q(1769, 1000), -Q(1767, 1000), False)

    for q in b + [J(3), J(5), J(6)]:
        assert max(map(abs, bounds(q))) < 16
    d = add(mul(B(6), B(5)), scale(-2, B(3)))
    e = add(mul(B(6), J(5)), mul(B(5), J(6)), scale(-2, J(3)))
    f = mul(J(6), J(5))
    for v, degree in zip((d, e, f), (5, 13, 21)):
        assert len(v) == degree + 1
        assert max(bounds(v)) < -Q(1, 32)
        print("degree", degree, "centered coefficient < -1/32 PASS")


if __name__ == "__main__":
    assert 9 * 34**8 < 2**44 and 19**8 < 2**34 and Q(51, 50)**13 < 2
    for m, n in [(5, 10), (6, 8), (7, 7)]:
        assert Q(2**(m+n+1), (m+n+1) * comb(m+n, m)) < 2
    first_condition()
    fourth_condition()

