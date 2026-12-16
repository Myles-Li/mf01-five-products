"""Check the overlapping loci for p1=p3=0, (12,14)."""
from joint12 import finite12,inf12,checkinf,checkfin
from centered_system import W6,full
from local14 import weight,mons
from flint import fmpq_mpoly_ctx,ctx
from math import comb
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1

def direct():
    h=finite12()
    R=h[0].context()
    A,B,F,C,L=R.gens()
    g=52*(C+F+L/2)/23
    D=-L-23*g/24
    X=[R.constant(0)]*33
    for i,n,y in [(0,16,R.constant(1)),(0,15,A),(0,14,B),(0,13,C),(0,12,D),(1,13,F),(1,12,L)]:
        for j in range(n+1):X[2*j+i]+=y*((-1)**(n-j)*comb(n,j))
    for j in range(12):X[2*j+1]+=g*(23*(-1)**(11-j)*comb(11,j))/(2*j+1)
    for k in range(1,14):assert not sum(comb(j,k)*X[j] for j in range(k,33))
    for k in range(1,12):assert not sum((-1)**(j-k)*comb(j,k)*X[j] for j in range(k,33))
    assert not X[31] and not X[29]
    def frac(q,n):
        V=[X[32]]
        for k in range(1,n+1):
            V.append(sum(((q+1)*j-q*k)*X[32-j]*V[k-j] for j in range(1,k+1))/(q*k))
        return V[::-1]
    S=frac(2,16);T=frac(4,8)
    def sq(V,k):return sum(V[j]*V[k-j] for j in range(k+1))
    G=[sq(S,k)-X[k] for k in range(16)]
    M={}
    for j in range(4,0,-1):
        M[j]=G[j+8]
        for i in range(9):G[j+i]-=M[j]*T[i]
    assert h==[sq(T,7)-S[7],G[15],G[14],G[13],M[3],G[7]]
    # The seventh and fifth slots are checked using p1=p3=0.
    assert not T[7] and not T[5]
    assert h[0]==-g/2+3*(A*L+B*F)/8-21*A*A*F/64
    even=h[2].compose(A,B,F*0,C*0,L*0)
    assert even and all(weight(v,(1,2,0,0,0))==9 for v in even.monoms())
    print("endpoint expansion, high coefficients and zero-locus checks passed",flush=True)
def count():
    def number(w,d):return sum(weight(m,w)==d for m in mons(d,w))
    n=number((1,2,4),79)-number((1,2,4),61)
    m=number((2,4,6),72)-number((2,4,6),54)
    assert (n,m)==(164,52)
    h=inf12()
    Z,V,F,C,L=h[0].context().gens()
    assert h[2].derivative(1)(0,0,0,0,0)!=0
    assert not h[2](0,0,0,0,0)
    for w,f in zip(W6,h):
        if w%2:assert all(i>=3 or k or s for (i,j,k,r,s) in f.monoms())
    assert sum(1 for i in range(1,20,2) for j in range(10) if i+2*j<=19 and (i<3 or not j))==19
    y=checkfin(16)
    z=checkinf(19)
    assert y[:2]==((810,509,380,129),68)
    assert z[:2]==((1257,605,560,45),26)
    print('whole even part, infinity, extra finite and infinity:',n,m,y[:2],z[:2],flush=True)
    assert n+m+y[1]+z[1]==310
    out=full(12,14,79)
    print(out.splitlines()[-1])
    assert out.strip().endswith('weight 79 columns 31389 codimension at most 310')
if __name__=='__main__':
    direct()
    count()
