"""Degree-one residue field in the ordinary 180 chart.
No use of W, a five-coordinate projection, J6, or divisions by chart pivots.
Run from the MF-01 directory. Only python-flint is required.
"""
from itertools import product
from collections import Counter
from math import comb
from flint import ctx,nmod_mpoly_ctx,nmod_poly
if not __debug__:
    raise RuntimeError("enable assertions")
ctx.threads = 1
p=13
x = nmod_poly([0,1],p)
one = x**0

def initial():
    """At z=1, compute just J_7,G_15,G_14 in descending powers."""
    T = nmod_mpoly_ctx.get(('a','b','c','d','e','g'),p)
    a,b,c,d,e,g = T.gens()
    Q = [T.constant(1),a,b,c,d,e]
    P = [sum(((-1)**(i-j)*comb(15,i-j)*Q[j] for j in range(6) if 0<=i-j<=15),0*a) for i in range(19)]
    P[6]+=g
    def sqrt_trunc(F,n):
        R = F[:1]
        for i in range(1,n+1):
            R.append(7*(F[i]-sum((R[j]*R[i-j] for j in range(1,i)),0*a)))
        return R
    S = sqrt_trunc(P,16)
    B = sqrt_trunc(S,8)
    def gap(R,F,n):
        return sum(R[j]*R[n-j] for j in range(n+1-len(R),len(R)))-F[n]
    J = gap(B,S,9)
    U = gap(S,P,17)
    V = gap(S,P,18)
    # Independent binomial derivation. In characteristic 13, the square
    # root through order 18 is P^7*(1-P_1^13*y^13/2); the fourth root
    # through order 9 is P^10. Rebuild the input from (1-y)^2 and (1-y^13).
    def mult(X,Y):
        return [sum((X[j]*Y[i-j] for j in range(max(0,i+1-len(Y)),min(i+1,len(X)))),a*0)
                for i in range(min(19,len(X)+len(Y)-1))]
    W=mult(Q,[1,-2,1])
    W[6]+=g
    F=mult(W,[1]+[0]*12+[-1])
    assert P==F
    F2=mult(F,F)
    F4=mult(F2,F2)
    F5=mult(F4,F)
    F7=mult(F5,F2)
    F10=mult(F5,F5)
    J2=-2*F10[9]
    h17=F7[17]-7*P[1]**13*F7[4]
    h18=F7[18]-7*P[1]**13*F7[5]
    assert J==J2 and U==-2*h17 and V==-2*h18-P[1]*h17
    def split(F,degree):
        # Collect e^i g^j while retaining polynomial coefficients in a,b,c,d.
        parts = {}
        for ex,c0 in F.to_dict().items():
            i,j = ex[4:]
            assert i+j<=degree
            parts.setdefault((i,j),{})[ex[:4]+(0,0)]=int(c0)
        return {ij:T.from_dict(data) for ij,data in parts.items()}
    return split(J,1),split(U,3),split(V,3)

def lines(vals,counters):
    j0=vals.get((0,0),0)
    je=vals.get((1,0),0)
    jg=vals.get((0,1),0)
    if jg:
        counters["solve_g"]+=1
        yield x,-pow(jg,-1,p)*(j0*one+je*x)
    elif je:
        counters["solve_e"]+=1
        yield (-j0*pow(je,-1,p))*one,x
    elif not j0:
        counters["zero_J"]+=1
        for e in range(1,p):
            yield e*one,x
    else:
        counters["constant_nonzero"]+=1

def first_three(counters):
    J,U,V = initial()
    field = x**p-x
    for abcd in product(range(p),repeat=4):
        args = abcd+(0,0)
        j = {ij:int(f(*args)) for ij,f in J.items()}
        for e,g in lines(j,counters):
            if not e or not g:
                continue
            counters['lines']+=1
            powers = {(i,j):e**i*g**j for i,j in U.keys()|V.keys()}
            def sub(row):
                return sum((int(f(*args))*powers[ij] for ij,f in row.items()),0*one)
            H = sub(U).gcd(sub(V)).gcd(field)
            if H.degree()<=0:
                continue
            for t,mult in H.roots():
                assert mult==1
                ev,gv=int(e(t)),int(g(t))
                if ev and gv and (1+sum(abcd)+ev)%p:
                    counters["three_open"]+=1
                    yield abcd+(ev,gv)

def at_infinity(P):
    """Root by cancellation of the largest remaining x power, including x^0."""
    n=P.degree()//2
    R=x**n
    for j in range(n-1,-1,-1):
        R+=7*int((P-R*R)[n+j])*x**j
    assert (P-R*R).degree()<n
    return R

def direct(point,counters):
    a,b,c,d,e,g = point
    Q = nmod_poly([e,d,c,b,a,1],p)
    P = x**12*(x-1)**15*Q + g*((x-1)**26-1)
    assert P(0)==0 and int(P(1))==-g%p
    S=at_infinity(P)
    B=at_infinity(S)
    G=S*S-P
    J=B*B-S
    assert J.degree()<=6 and G.degree()<=13
    if G[13]:
        return
    counters["four_open"]+=1
    L=G//B
    L-=int(L[0])
    E=G-B*L
    assert E.degree()<=8
    if 2*L[3] != B[7]*L[4]:
        return
    counters["five_open"]+=1
    if E[7] != B[7]*E[8]:
        return
    counters["six_open"]+=1
    def project(C):
        Z=C-int(C[8])*B
        assert Z.degree()<=6
        return tuple(map(int,(Z[6],Z[5],Z[3]-7*B[7]*Z[4])))
    j,eta,q = map(project,(J,E,L*L))
    equations = [4*j[i]*x*x-4*eta[i]*x+q[i] for i in range(3)]
    H=equations[0].gcd(equations[1]).gcd(equations[2])
    print("six high rows",point,"L",L,"j",j,"eta",eta,"q",q,"gcd",H,flush=True)
    # A necessary projective test. Infinity would require all j_i zero.
    assert any(j) and H==one
    assert equations[0]==12*x*(x-3) and equations[2]==3*x**2-2*x+7
    assert (12**2*int(equations[2](0))*int(equations[2](3)))%p==1
    return point

def check():
    counters=Counter()
    result = []
    for point in first_three(counters):
        if direct(point,counters):
            result.append(point)
    print("Counts",dict(counters),flush=True)
    assert sum(counters[key] for key in ("solve_g","solve_e","zero_J","constant_nonzero"))==13**4
    assert [counters[k] for k in ('three_open','four_open','five_open','six_open')]==[1660,122,8,1]
    assert result==[(7,5,2,1,6,2)]
    return result
if __name__=="__main__":
    check()
