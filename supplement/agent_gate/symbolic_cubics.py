"""Symbolic column generator for the ordinary 180 chart in characteristic 13.

W=[1,W1,...,W7] over a flint nmod_mpoly ring. Return ascending coefficient
lists in r. In columns(W), use the following common denominators:
j : 1 (before adding d/r to j3)
A, R[i], Rs[i] : delta
q : delta**2
d : delta*alpha
b : delta*alpha*W7
The entry Rs[i] represents the y^i coefficient of R^*.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_ordinary27_zero import nmod_mpoly_ctx, root, prod, conv
if not __debug__:
    raise RuntimeError("enable assertions")

def det3(m):
    (a,b,c),(d,e,f),(g,h,i) = m
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
def scaled_solve(M, rhs):
    return [det3([[rhs[i] if j==k else M[i][j] for j in range(3)] for i in range(3)]) for k in range(3)]
def axpy(a,b,c):
    """a+b*c, with a,c lists and b scalar."""
    return [a[i]+b*c[i] if i < min(len(a),len(c)) else (a[i] if i < len(a) else b*c[i]) for i in range(max(len(a),len(c)))]
def mul(a,b):
    return prod(a,b,len(a)+len(b)-2)
def scale(s,a):
    return [s*v for v in a]
def wedge(B,D):
    return axpy(mul(B[0],D[1]),-1,mul(B[1],D[0]))
def wedge0(a,b):
    return a[0]*b[1]-a[1]*b[0]

def columns(W):
    one = W[0]
    zero = one*0
    H = root(W,18)
    C = root(H,8)
    V = prod(prod(C,C,7),C,7)
    c = C[1]/2
    alpha = C[1]+c
    pp = (C[2]-c*c)/2
    bb = C[3]/2-c*pp
    def entry(n,i):
        return (n-2*i-6)*V[n-i]
    M = [[entry(n,i) for i in (3,4,5)] for n in (5,6,7)]
    delta = det3(M)
    def pair(slope):
        e,r = (zero,one) if slope else (one,zero)
        rhs = [2*(n-3)*H[n]*e - (entry(n,1)+c*entry(n,2))*r for n in (5,6,7)]
        sn,tn,ln = scaled_solve(M,rhs)
        D = [zero,delta*r,c*delta*r,sn,tn,ln]
        f = [2*(3-n)*H[n]*delta*e+sum((entry(n,i)*D[i] for i in range(1,min(n,5)+1)),zero) for n in range(8)]
        assert not any(f[5:])
        pre = prod(C,D,10)
        R = pre[:7] + [zero]
        for n in range(8,19):
            v = sum(((7+n-2*i)*W[n-i]*R[i] for i in range(n-7,n)),zero)
            R.append((v-conv(H,f,n))/(n-7))
        d = R[15]
        sigma = d-alpha*R[14]
        tail = [alpha*W[7]*(R[i]-pre[i])+sigma*W[i-7] for i in range(7,11)]
        b = [tail[0],tail[1],tail[3]-c*tail[2]]
        A = [sn-pp*delta*r,tn-bb*delta*r+c*(sn-pp*delta*r)]
        return {"D":D,"Rs":R,"d":[d],"b":b,"A":A}
    r0,r1 = pair(False),pair(True)
    Z = {k:[[a,b] for a,b in zip(r0[k],r1[k])] for k in r0}
    Z['d'] = Z['d'][0]
    J = [conv(C,C,n)-H[n] for n in range(10,14)]
    j = [J[0],J[1],J[3]-c*J[2]]
    rn,sn,tn = [Z['D'][i] for i in (1,3,4)]
    q = axpy(scale(2,mul(sn,tn)),-c,mul(sn,sn))
    q = axpy(q,-2*c*c,mul(rn,tn))
    q = axpy(q,c*C[4]-C[5],mul(rn,rn))
    Z.update(delta=delta,alpha=alpha,W7=W[7],j=j,q=q,R=Z['Rs'][:7])
    return Z

def quadratics(Z):
    """r*R*_{13+i} - d R_i, i=3..5, scaled by delta**2*alpha."""
    zero = Z['delta']*0
    return [axpy([zero]+scale(Z['delta']*Z['alpha'],Z['Rs'][13+i]),-1,mul(Z['d'],Z['R'][i])) for i in (3,4,5)]

def pivots(Z):
    """X,D,Y,m numerators with denominators delta*alpha*W7, delta,
    delta**2*alpha*W7 and delta*alpha respectively."""
    j,A,b,d = (Z[k] for k in ('j','A','b','d'))
    const = [[x] for x in j]
    return wedge(const,b),wedge(const,A),wedge(b,A),[d[0],d[1]+Z['delta']*Z['alpha']*j[2]]

def cubics(Z):
    """V(r),T(r) scaled by delta**3*alpha**2*W7**2 and delta**3*alpha**2*W7."""
    delta,alpha,w7 = (Z[k] for k in ('delta','alpha','W7'))
    x,d,y,m = pivots(Z)
    zero = delta*0
    V = axpy(scale(2,mul(x,y)),-delta*alpha**2*w7**2,[zero]+mul(d,d))
    T = axpy(scale(alpha,mul(x,Z['q'])),2,mul(m,y))
    T = axpy(T,-2*delta*alpha,[zero]+mul(Z['b'][2],d))
    return V,T

def cubic_u(Z):
    """The coefficients of U(u) with a single common denominator delta*alpha*W7."""
    delta,alpha,w7,j,A,b = (Z[k] for k in ('delta','alpha','W7','j','A','b'))
    A0,A1 = zip(*A)
    b0,b1 = zip(*b)
    aw = alpha*w7
    def div(x,y):
        t,r = divmod(x,y)
        assert not r
        return t
    return [-wedge0(j,b0)/2,
            aw*wedge0(j,A0)/2 + div(wedge0(b1,b0),delta*aw),
            -div(wedge0(b1,A0)+wedge0(A1,b0),delta),
            aw*div(wedge0(A1,A0),delta)]
def free_W():
    T = nmod_mpoly_ctx.get(('a','b','c','d','e','f','h'),13)
    return [T.constant(1),*T.gens()]
def weight(f):
    return sum(x*y for x,y in zip(f.monoms()[0],range(1,8)))

def check():
    from agent_gate.verify_cubics import pencil,equations,one,X
    from random import Random
    W = free_W()
    Z = columns(W)
    U = cubic_u(Z)
    qq = quadratics(Z)
    V,T = cubics(Z)
    for label,L in [('U',U),('V',V),('T',T)]:
        print(label,"weights",list(map(weight,L)),"term counts",list(map(len,L)),flush=True)
    gen = Random(18015)
    fixtures = [([1,1,2,4,11,7,9,8],7,10)]
    fixtures += [([1,gen.randrange(1,13)]+[gen.randrange(13) for _ in range(5)]+[gen.randrange(1,13)],None,None) for _ in range(8)]
    count=0
    for a,v,r in fixtures:
        def ev(x):
            return int(x(*a[1:]))
        def row(fs):
            return sum((ev(x)*X**i for i,x in enumerate(fs)),one*0)
        delta,alpha,w7 = (ev(Z[k]) for k in ('delta','alpha','W7'))
        if not delta*alpha*w7:
            assert v is None
            continue
        d,j,A,b,q = pencil(a)
        u,_,_,vv,tt,_ = equations(d,j,A,b,q)
        assert row(U) == u*(delta*alpha*w7)
        assert row(V) == vv*(delta**3*alpha**2*w7**2)
        assert row(T) == tt*(delta**3*alpha**2*w7)
        assert row(Z['d']) == d*(delta*alpha)
        assert row(Z['q']) == q*(delta**2)
        for k,vec,den in [('A',A,delta),('b',b,delta*alpha*w7)]:
            assert [row(fs) for fs in Z[k]]==[x*den for x in vec]
        if v is not None:
            assert all(not row(h)(r) for h in qq)
        count+=1
    print(count,"sets of symbolic polynomials agree with independent scalar evaluations.")
if __name__=='__main__':
    check()
