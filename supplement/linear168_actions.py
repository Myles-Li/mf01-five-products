"""Read homogeneous reduction rules with h1=1 and build coordinate actions."""
from functools import lru_cache
from flint import nmod_poly,nmod_mat,ctx
ctx.threads=1
if not __debug__:raise RuntimeError("enable assertions")
wt=(1,2,3,4,4,5,7,13,19)
def dec(a):
    m=tuple(a>>s&127 for s in range(56,-1,-7))
    assert a>>63==0
    return m
def weight(m):return sum(i*j for i,j in zip(wt[1:],m))
def read(path):
    rules={}
    with open(path) as f:
        for row in f:
            d,n,m=map(int,row.split())
            K=[dec(int(next(f))) for _ in range(n)]
            assert len(set(K))==len(K) and all(k[0]+weight(k[1:])==d for k in K)
            for _ in range(m):
                h,l,*cs=map(int,next(f).split())
                a=dec(h)
                assert a[0]+weight(a[1:])==d and len(cs)==l<=n
                assert all(0<=c<13 for c in cs)
                eq={k[1:]:c for k,c in zip(K,cs)if c}
                assert all(weight(k)<weight(a[1:])or(weight(k)==weight(a[1:]) and k>a[1:])for k in eq)
                if a[1:] not in rules:rules[a[1:]]=eq
    return [k[1:]for k in K],rules
def unit(i):return tuple(int(i==j)for j in range(8))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def actions(path):
    B,rules=read(path)
    idx={m:i for i,m in enumerate(B)}
    N=len(B)
    assert len(idx)==N and not any(B[0])
    print('basis',N,'rules',len(rules),flush=True)
    @lru_cache(None)
    def red(m):
        if m in idx:return nmod_poly([0]*idx[m]+[1],13)
        if m in rules:
            h=nmod_poly([],13)
            for k,c in rules[m].items():h+=red(k)*c
            return h
        for i,v in enumerate(m):
            if not v:continue
            sub=m[:i]+(v-1,)+m[i+1:]
            if sub in idx:continue
            h=nmod_poly([],13)
            for j,c in enumerate(red(sub).coeffs()):
                if c:
                    k=add(B[j],unit(i))
                    assert weight(k)<weight(m)or(weight(k)==weight(m) and k>m)
                    h+=red(k)*c
            return h
        raise ValueError(('missing',m))
    def row(m):
        y=red(m).coeffs()
        assert len(y)<=N
        return y+[0]*(N-len(y))
    M=[nmod_mat([row(add(k,unit(i)))for k in B],13)for i in range(8)]
    return B,M
if __name__=='__main__':
    B,M=actions('tmp/lin168.rules')
    print('ranks',[m.rank()for m in M],flush=True)
    print('commutators',[(M[0]*m-m*M[0]).rank()for m in M[1:]],flush=True)

def krylov(B,M):
    n=len(B)
    V=nmod_mat([[1]+[0]*(n-1)],13)
    X=M[0]
    while V.nrows()<n:
        V=nmod_mat(V.tolist()+(V*X).tolist()[:n-V.nrows()],13)
        if V.nrows()<n:X=X*X
    print('krylov',V.rank(),flush=True)
    assert V.rank()==n
    row=nmod_mat([V.tolist()[-1]],13)*M[0]
    C=nmod_mat(row.tolist()+[A.tolist()[0]for A in M],13)*V.inv()
    z=[nmod_poly(v,13)for v in C.tolist()]
    t=nmod_poly([0,1],13)
    assert z[1]==t
    return t**n-z[0],z[1:]
def endpoint(B,M):
    data=krylov(B,M)
    assert data is not None
    from linear168 import system
    _,W,_,_,gam,F=system()
    m,T=data
    v,u,g=T[-3:]
    def ev(p):
        s=0*m
        for ex,a in p.to_dict().items():
            t=m**0*int(a)
            for x,i in zip(T[:5]+[u],ex[1:]):
                if i:t=t*pow(x,int(i),m)%m
            s+=t
        return s%m
    assert ev(gam)==g and ev(W[7])==v and all(not ev(f) for f in F.values())
    D=pow(g,13,m)-sum(pow(ev(x),13,m)*pow(u,19-i,m) for i,x in enumerate(W))
    k=m.gcd(D)
    print('gcd endpoint',k.degree(),'gamma',k.gcd(g).degree(), 'v',k.gcd(v).degree(),flush=True)
    if k.degree()<30:print(k)
    assert k==nmod_poly([10,1],13) and k.gcd(g)==k and k.gcd(v).degree()==0
if __name__=='__main__':endpoint(B,M)
