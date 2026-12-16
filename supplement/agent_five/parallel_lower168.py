"""Generic lower length in the auxiliary parallel system.
The polynomial d is used as the nilpotent parameter in this script.
The polynomial u is used as z in the fourth-power family.
"""
from parallel_line168 import *
R,F,j,e,q,A,B,C=raw()
a,b,c,d,f,h,v,u,g=R.gens()
O=0*a
I=a**0
cube=[I,b,c,O,O,O,O,u,O]
f9=F[0].compose(*cube)
linear=b+10*c+7
quad=b**3+3*b**2+2*b*c+10*c**2+c


def cut(p,n=2):
    return R.from_dict({m:r for m,r in p.to_dict().items() if m[3]<=n})


def evaluate(P):
    """Evaluate all 23 equations except the final secant condition modulo d^3."""
    @lru_cache(None)
    def expand(m):
        if not any(m):return I
        i=next(i for i,k in enumerate(m)if k)
        return cut(P[i]*expand(m[:i]+(m[i]-1,)+m[i+1:]))
    def phi(p):return sum((int(r)*expand(tuple(map(int,m))) for m,r in p.to_dict().items()),O)
    L=[tuple(phi(t)for t in row)for row in mats()]
    terms=[phi(t)for t in F+[A,B]]+[cut(det([L[i]for i in ix]))for ix in indices]
    return terms,L,phi


def cube_jets():
    assert f9==11*linear*quad
    # The three roots in c are nonzero and simple over F_13(b).
    base=f9.subs({"b":1})
    assert base==8*(c**3+5*c**2+10*c+5) and base.gcd(base.derivative("c"))==I
    assert not any(x%f9 for x in evaluate(cube)[0])
    print("Cubic family: exact identities, length 3*19 after endpoint")
    P=[I,b,c,c*d,f*d*d,h*d*d,2*c*c*d+v*d*d,O,g*d*d]
    values=evaluate(P)[0]
    eq=[]
    for p in values:
        for k in range(2):
            y=(p if k==0 else p.derivative("d")).subs({"d":0})
            # Reduce by the actual perturbed F9, not just the value at d=0.
            assert not y%f9
            p-=y//f9*d**k*values[0]
        z=(p.derivative("d").derivative("d").subs({"d":0})/2)%quad
        L=[z.derivative(k)for k in (4,5,6,8)]
        bias=z.subs({"f":0,"h":0,"v":0,"g":0})
        assert all(not any(m[i] for i in (4,5,6,8))for w in L for m in w.monoms())
        assert z==sum(x*y for x,y in zip(L,(f,h,v,g)))+bias
        eq.append(L+[bias])
    # Linear system for arbitrary second-order corrections f,h,v,g.
    M=[eq[i]for i in (1,2,3,14)]
    den=det([r[:4]for r in M])%quad
    assert den.subs({"b":1}).gcd(quad.subs({"b":1}))==I
    assert all(not det(M+[row])%quad for row in eq)
    print("Extensions at u=0: additional length 1+2+2")


def fourth():
    z=u
    k=9*z+6
    l=z-k
    V=prod([comb(4,i)*(-z)**i for i in range(5)],[I,-k],5)
    V[3]+=l*d
    V[4]-=2*l*d*z
    V[5]+=l*d*z*z-3*l*d*d/2
    Q=prod(V,V,7)
    W=prod(Q,Q,7)
    P=[cut(y) for y in Q[1:7]+[W[7],z**13,O]]
    assert P[0]==I and P[1]==6*z*z+9*z+10
    assert P[2].derivative("d").subs({"d":0})==10*z+1
    assert P[6].subs({"d":0})==(-z)**3*k**4
    assert P[5] and P[7]==z**13
    # The endpoint equation holds on the reduced point and is a 13th power.
    core=[x.subs({"d":0}) for x in W]
    assert not sum(x*z**(7-i)for i,x in enumerate(core))
    term,L,phi=evaluate(P)
    assert all(not cut(p,1) for p in term)
    def deriv(i,p):
        return phi(p.derivative(i)).subs({"d":0})
    def col(i):
        L0=[tuple(p.subs({"d":0}) for p in row) for row in L]
        D0=[tuple(deriv(i,p) for p in row)for row in mats()]
        return [deriv(i,t)for t in F+[A,B]]+[
            sum(det([D0[k] if k==j else L0[k] for k in ix])for j in ix)
            for ix in indices]
    # c has no further correction. Allow second-order changes in d,f,h,v,u,g.
    cols=[col(i) for i in range(3,9)]
    cols.append([r.derivative("d").derivative("d")/2 for r in term])
    def cv(p):
        assert all(not sum(x for i,x in enumerate(m)if i!=7)for m in p.monoms())
        X=nmod_poly([0,1],13)
        return sum((X**int(m[7])*int(r)for m,r in p.to_dict().items()),0*X)
    matrix=[[cv(y)for y in row] for row in zip(*cols)]
    minor=[matrix[i] for i in (0,1,2,3,4,14)]
    sol=[(-1)**i*det([row[:i]+row[i+1:] for row in minor]) for i in range(7)]
    assert sol[-1] and all(not sum(a*b for a,b in zip(row,sol))for row in matrix)
    print("Fourth powers: cofactor degrees",[x.degree() if x else -1 for x in sol])
    print("Additional length 2*3. Generic lower bound",3*19+1+2+2+2*3)


if __name__=="__main__":
    cube_jets()
    fourth()
