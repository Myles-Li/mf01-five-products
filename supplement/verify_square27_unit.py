"""Three asymmetric pairs of contact sum 27: square roots near a unit cubic."""
from math import comb
from flint import fmpq, fmpq_mat, fmpq_poly, nmod_mpoly_ctx
from even_tail13 import red, val

if not __debug__:
    raise RuntimeError("enable assertions")


def coeff(a,i):
    # P_i' is divisible by x^(a-1)(x-1)^(b-1); degrees 26..32 prescribed.
    b=27-a
    out=[]
    for j in range(27+i):
        d=26+i-j
        s=sum((-1)**(d-k)*comb(b-1,d-k)*comb(b+k-2,k)
              for k in range(min(i,d)+1))
        out.append(fmpq((26+i)*s,j) if j else fmpq(0))
    f=fmpq_poly(out)
    x=fmpq_poly([0,1])
    assert not f.derivative()%(x**(a-1)*(x-1)**(b-1))
    assert all(f[j]==int(j==26+i) for j in range(26,33))
    assert all(val(v)>=0 for v in out)
    if i==0:
        assert all(red(f[j])=={26:1,13:11}.get(j,0) for j in range(1,33))
    if a==12:
        w=(x**13-1)*(x**(26+i-13)+i*x**12)-(1+i)*x**13
        assert all(red((f-w)[j])==0 for j in range(1,33))
    return f


def inner(a):
    x=fmpq_poly([0,1])
    P=[coeff(a,i)for i in range(7)]
    Y=[x**13]
    for j in range(12,-1,-1):
        Y[0]+=(P[0][13+j]-(Y[0]**2)[13+j])/2*x**j
    M=fmpq_mat([[2*Y[0][j-i]if 0<=j-i<=16 else 0 for i in range(17)]
                for j in range(13,30)])
    assert val(M.det())==0
    N=M.inv()
    def solve(p):
        return fmpq_poly((N*fmpq_mat([[p[i]]for i in range(13,30)])).entries())
    G=[Y[0]**2-P[0]]
    for i in range(1,7):
        Y.append(solve(P[i]))
        G.append(2*Y[0]*Y[i]-P[i])
    for i in (1,2):
        for j in range(1,i+1):
            f=-Y[i]*Y[j]*(1 if i==j else 2)
            G.append(2*Y[0]*solve(f)-f)
    assert not any(f[i] for f in G for i in range(13,30))
    for j in range(3,13):
        assert val(G[0][j])>=2
        assert all(val(G[i][j])>=1 or (i==j>=4 and red(G[i][j])==1) for i in range(1,7))
    return G


def check(a):
    T=nmod_mpoly_ctx.get(('p','l','k'),13)
    p,l,k=T.gens()
    G=inner(a)
    f=[p*p*red(G[0][j]/169)+p*l*red(G[1][j]/13)+p*k*red(G[2][j]/13)
       +l*l*red(G[7][j])+l*k*red(G[8][j])+k*k*red(G[9][j])
       for j in range(12,9,-1)]
    order=((2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,1),(0,0,2))
    print(a,27-a,[[int(h[t]) for t in order]for h in f])
    assert f[0].subs({'k':0}).gcd(f[1].subs({'k':0}))==1
    assert all(h[0,2,0] for h in f[:2])
    g=f[0].resultant(f[1],1).gcd(f[0].resultant(f[2],1))
    if a!=12:
        assert g==1
    else:
        assert g==p
        assert f[0].subs({'p':0}).gcd(f[1].subs({'p':0}))==l+2*k
        assert f[0].compose(p,l-2*k,k)==7*p*p+2*p*l+10*p*k+12*l*l+7*l*k
        assert f[1].compose(p,l-2*k,k)==8*p*p+10*p*l+12*p*k+10*l*l


if __name__=="__main__":
    for a in (10,11,12):
        check(a)
    print("three pairs with sum 27, exact inner coefficients and exceptional ray checked")

