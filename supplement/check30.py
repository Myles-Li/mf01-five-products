"""Certificate excluding contact sum 30 for 8 <= a <= 15. python-flint 0.9.0.
One thread. No floating point. See PROOF_210.md for the rank/degree argument.
"""
from functools import reduce
from math import comb
from flint import ctx, fmpq, fmpq_mat, fmpq_mpoly_ctx, nmod_mpoly_ctx, fmpz
ctx.threads = 1
if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")

R=fmpq_mpoly_ctx.get(('v','u','t'))
v,u,t=R.gens()
one=R.constant(1)

def gcd(fs):
    return reduce(lambda x,y: x.gcd(y),fs)

def conditions(a):
    b=30-a
    def coef(j):
        return (-1)**j*comb(b-1,j) if 0<=j<b else 0
    # P(0)=0. p[j] is the coefficient of x^(32-j).
    p=[sum(y*coef(j-i) for i,y in enumerate((one,t,u,v)))*32/(32-j)
       for j in range(32)]
    def sqrt_series(h,N):
        assert h[0]==1
        s=[one]
        for j in range(1,N+1):
            s.append((h[j]-sum(s[i]*s[j-i] for i in range(1,j)))/2)
        return s
    s=sqrt_series(p,19)
    return [sqrt_series(s,9)[9]]+s[17:20],sum(p)

def length_lower_bound(F,H,u0,t0,d):
    # Exact vector space dimension of Q[U,T]/(F,H,(U,T)^d), after translation.
    basis=[(j,w-j) for w in range(d) for j in range(w+1)]
    index={ij:i for i,ij in enumerate(basis)}
    rows=[]
    for h in (F,H):
        assert h.degrees()[0]==0
        shifted=h.compose(v,u+u0,t+t0)
        terms=[(j,k,c) for (_,j,k),c in shifted.to_dict().items() if j+k<d]
        for r,s in basis:
            row=[0]*len(basis)
            for j,k,c in terms:
                if r+s+j+k<d:
                    row[index[r+j,s+k]]=c
            if any(row):
                rows.append(row)
    return len(basis)-fmpq_mat(rows).rank() if rows else len(basis)

def upper_bound(G,p):
    # Project modulo p. Reduction of the first projection is done directly
    # from the rational polynomials, so no specialization assumption there.
    assert fmpz(p).is_prime()
    S=nmod_mpoly_ctx.get(('v','u','t'),p)
    def red(f):
        return S.from_dict({key:int(q.p)*pow(int(q.q),-1,p)%p
                            for key,q in f.to_dict().items()})
    for g,k in zip(G,(17,18,19)):
        assert all(i==0 and 2*j+l<=3*k for i,j,l in g.to_dict())
    assert G[1].degrees()[1]==27
    F,H,J=map(red,G)
    assert all(x.degrees()==y.degrees() for x,y in zip(G,(F,H,J)))
    A=H.resultant(F,1)
    B=H.resultant(J,1)
    # Weight bounds for Res_u(G18,G17) and Res_u(G18,G19).
    assert A.degrees()==(0,0,27*51)
    assert B.degrees()==(0,0,27*57)
    return int(A.gcd(B).degrees()[2])

def exceptional(a,G,fs,delta):
    if a%4==1:
        return 0
    b=30-a
    A=a+(-a)%4
    B=32-A
    dB=B-b
    assert 0<=dB<=2
    # Derivative of x^A (x-1)^B divided by 32*x^(a-1)*(x-1)^(b-1).
    t0=-fmpq(A,32)-dB
    u0=fmpq(A*dB,32)+comb(dB,2)
    D={8:18,10:9,11:15,12:15,14:12,15:15}[a]
    lengths=[length_lower_bound(G[1],g,u0,t0,D) for g in (G[0],G[2])]
    # At this one projected point, all three projections force u=u0.
    gu=gcd([g.subs({2:t0}) for g in G])
    assert gu and gu.degrees()[1]>0
    assert (u-u0)**int(gu.degrees()[1]) % gu == 0
    fixed={1:u0,2:t0}
    gv=gcd([f.subs(fixed) for f in fs])
    assert gv and gv.degrees()[0]==1 and delta.subs(fixed)%gv==0
    print('  special:',t0,u0,'D=',D,'lengths=',lengths,'gcd_v=',gv)
    return min(lengths)

def square_family(a,fs,delta):
    if a%2:
        return 0
    # Here t is temporarily used as a fresh parameter c.
    c=t
    b=30-a
    T=fmpq(b,32)-1-fmpq(31,16)*c
    U=30*(comb(b,2)+2*b*c+c*c)/32-comb(b-1,2)+(b-1)*T
    V=-29*(comb(b,3)+2*comb(b,2)*c+b*c*c)/32+comb(b-1,3)-comb(b-1,2)*T+(b-1)*U
    assert delta.compose(V,U,T)==0
    assert all(f.compose(V,U,T)==0 for f in fs[1:])
    L=fs[0].compose(V,U,T)
    assert L and L.degrees()==(0,0,9)
    # Remove the repeated special point, then count all distinct other roots.
    c0=0 if a%4==2 else 1
    t0=-fmpq(a+(-a)%4,32)-(32-a-(-a)%4-b)
    assert T(0,0,c0)==t0
    while L(0,0,c0)==0:
        L=L/(c-c0)
    assert L.gcd(L.derivative(2)).is_constant()
    return int(L.degrees()[2])

def verify(a,prime=1000003):
    print("a,b =",a,30-a)
    fs,delta=conditions(a)
    assert fs[0].degrees()[0]==3
    assert all(i<3 or (j==k==0) for i,j,k in fs[0].to_dict())
    G=[fs[0].resultant(f,0) for f in fs[1:]]
    hi=upper_bound(G,prime)
    m=exceptional(a,G,fs,delta)
    n=square_family(a,fs,delta)
    print("  gcd degree at most",hi,"accounted for by",m,"+",n,flush=True)
    assert hi==m+n
    return hi

if __name__=='__main__':
    for a in range(8,16):
        verify(a)
    print('PASS: no distinct endpoint values in the eight cases with sum 30.')
