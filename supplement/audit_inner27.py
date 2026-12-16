"""Independent integer replay at the nonsquare (-8,-7) direction.
Only Python's standard library. The final test takes formal roots of P itself.
"""
from fractions import Fraction
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")
p=13
precision=36
mod=p**precision
half=pow(2,-1,mod)

def multiply(u,v):
    a=[0]*(len(u)+len(v)-1)
    for i,s in enumerate(u):
        for j,t in enumerate(v):
            a[i+j]+=s*t
    return [x%mod for x in a]


def root(P):
    r=[1]
    for i in range(1,len(P)//2+1):
        r.append(half*(P[-i-1]-sum(r[j]*r[i-j] for j in range(1,i)))%mod)
    return r[::-1]


def basis(i):
    # High derivative divided by x^11 (x-1)^14 via elementary long division.
    F=[0]*11+[comb(14,k)*(-1)**k for k in range(15)]
    high=[0]*32
    high[25+i]=26+i
    tail=high.copy()
    for j in range(31,24,-1):
        t=tail[j]
        for k in range(26):
            tail[j-25+k]-=t*F[k]
    q=[0]
    for j,v in enumerate(high):
        c=Fraction(v-tail[j],j+1)
        q.append(c.numerator*pow(c.denominator,-1,mod)%mod)
    return q


family=[basis(i) for i in range(7)]
def output(v):
    z=v[15]
    W=v[:15]+[z,z*z%mod]
    a=multiply(W,W)
    inner=[sum(a[26+i]*family[i][j]for i in range(7))%mod for j in range(33)]
    F=[(a[j]-inner[j])%mod for j in range(26)]
    S=[(v[j]*pow(z,14-j,mod))%mod for j in range(15)]+[1,1]
    return a,inner,F,S


def divide(G,B):
    a=G.copy()
    l=[0]*5
    for j in range(12,7,-1):
        l[j-8]=a[j]%mod
        for k,c in enumerate(B):
            a[j-8+k]-=l[j-8]*c
    return l,[t%mod for t in a[:8]]


def high(G,B):
    l,r=divide(G,B)
    return (4*l[3]-l[4])%mod,r[7]


def equations(v):
    a,inner,F,S=output(v)
    B=root(S)
    E=[int(j==12) for j in range(13)]
    H=[int(j==11) for j in range(13)]
    x,y=high(E,B)
    m,n=high(H,B)
    d=x*n-m*y
    z=v[15]
    r,s=high([F[j]*pow(z,10-j,mod)for j in range(11)]+[0,0],B)
    tail=[d*F[12]+z*z*(n*r-m*s), d*F[11]+z*(x*s-y*r),multiply(B,B)[7]-S[7]]
    return F[13:26]+[x%mod for x in tail]


def initial(b):
    r=[(family[2][j]-8*family[1][j]-7*family[0][j])%mod for j in range(29)]
    return [b*(t%p)%p for t in root(r)]+[0]


def solve(b):
    v=initial(b)
    e=equations(v)
    assert not any(t%p for t in e)
    cols=[]
    for j in range(16):
        a=v.copy()
        a[j]+=p
        cols.append([((u-r)//p)%p for u,r in zip(equations(a),e)])
    J=[list(row)+[int(i==j)for j in range(16)]for i,row in enumerate(zip(*cols))]
    for j in range(16):
        r=next(k for k in range(j,16) if J[k][j])
        J[j],J[r]=J[r],J[j]
        f=pow(J[j][j],-1,p)
        J[j]=[t*f%p for t in J[j]]
        for k in range(16):
            if j!=k:
                J[k]=[(u-J[k][j]*t)%p for u,t in zip(J[k],J[j])]
    for i in range(1,precision):
        e=equations(v)
        s=p**i
        assert all(t%s==0 for t in e)
        v=[w+s*((-sum(c*(f//s)for c,f in zip(row[16:],e)))%p)for row,w in zip(J,v)]
    assert not any(equations(v))
    return v


def audit(b):
    v=solve(b)
    z=v[15]
    assert z%169==13*{6:6,10:10}[b]
    c,inner,F,W=output(v)
    original=[a*pow(z,28-i,mod)%mod for i,a in enumerate(inner[:29])]
    original.extend([(v[13]*2*z+2*v[14])%mod,(1+2*v[14])%mod,2,1])
    # x^29 comes from 2 S13 + 2 S14 S15, with S15=1.
    assert all(inner[i] == original[i]*pow(z,i-28,mod)%mod for i in range(28,33))
    S=root(original)
    assert S==W
    B=root(S)
    J=[(u-v)%mod for u,v in zip(multiply(B,B),S)]
    G=[(u-v)%mod for u,v in zip(multiply(S,S),original)]
    assert not any(G[13:]) and not J[7]
    assert all(g%p**18==0 for g in G[3:13])
    a=[0]*3+[g//p**18 for g in G[3:13]]
    L,E=divide(a,B)
    L[0]=0
    _,Q=divide(multiply(L,L)+[0]*4,B)
    def pi(h):
        return [h[6],h[5],(h[3]-h[4]*half*half)%mod]
    rem=p**(precision-18)
    assert (4*L[3]-L[4])%rem==E[7]%rem==0
    j,e,q=map(pi,[J,E,Q])
    det=sum(j[i]*(e[i-2]*q[i-1]-e[i-1]*q[i-2])for i in range(3))%rem
    n=0 if b==6 else 15
    assert det%p**n==0 and det%p**(n+1)!=0
    print('integer replay',b,'valuation',n,'unit',det//p**n%p)


if __name__=='__main__':
    audit(6)
    audit(10)

