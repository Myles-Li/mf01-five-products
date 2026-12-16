from collections import Counter
from functools import lru_cache
weights=(3,4,5,6,7,13)
def wt(m):return sum(i*j for i,j in zip(m,weights))
def read(fn):
    def de(x):
        assert 0<=x<2**64
        return (x>>42,)+tuple((x>>i)&127 for i in range(35,-1,-7))
    rules={}
    with open(fn) as f:
        for degree,row in enumerate(f):
            d,n,r=map(int,row.split())
            assert d==degree
            B=[de(int(next(f)))for _ in range(n)]
            assert all(k[0]+wt(k[1:])==d for k in B)
            assert len(B)==len(set(B))
            for _ in range(r):
                m,s,*c=map(int,next(f).split())
                full=de(m)
                assert s==len(c)<=len(B) and full[0]+wt(full[1:])==d
                assert all(0<=t<13 for t in c)
                m=full[1:]
                rel=[(k[1:],t)for k,t in zip(B,c)if t]
                assert all(wt(k)<wt(m) or (wt(k)==wt(m) and k>m) for k,t in rel)
                rules.setdefault(m,rel)
    return [k[1:]for k in B],rules

