from read_b168 import *
import numpy as np
def plus(m,i,n):return m[:i]+(m[i]+n,)+m[i+1:]
def build(fn):
    B,R=read(fn)
    S={m:i for i,m in enumerate(B)}
    n=len(B)
    assert n<=1100
    M=np.zeros((6,n,n),np.int32)
    border=sorted({plus(m,i,1)for m in B for i in range(6)},key=lambda m:(wt(m),tuple(-t for t in m)))
    done=set([B[0]])
    unit=np.eye(n,dtype=np.int32)
    @lru_cache(None)
    def red(m):
        if m in S:return unit[S[m]]
        if m in R:
            assert len(R[m])<=n
            row=np.zeros(n,np.int32)
            for k,x in R[m]:
                if k in S:row[S[k]]+=x
                else:row+=x*red(k)
            assert 0<=np.min(row) and np.max(row)<=144*n
            return row%13
        for i,t in enumerate(m):
            if t and plus(m,i,-1)not in S:
                row=red(plus(m,i,-1))
                assert all(plus(B[j],i,1)in done for j in np.nonzero(row)[0])
                return (row@M[i])%13
        raise ValueError(m)
    for m in border:
        val=red(m)
        for i in range(6):
            p=plus(m,i,-1)
            if p in S:M[i,S[p]]=val
        done.add(m)
    assert all(not any(m) or all(plus(m,i,1)in done for i in range(6)) for m in B)
    assert not np.any((M<0)|(M>12))
    return B,M
if __name__=="__main__":
    B,M=build("tmp/bphi.rel")
    print(len(B))
    np.save("tmp/fixbact.npy",M.astype(np.uint8))
    y=np.random.default_rng(1).integers(0,13,len(B)).astype(np.float32)
    print("commutators",[(i,np.count_nonzero(((y@M[0])@M[i]-(y@M[i])@M[0])%13)) for i in range(1,6)])
    from flint import nmod_mat
    for i in (1,4,5):
        x=nmod_mat(M[i].astype(int).tolist(),13)
        print(i,x.rank(),(x**5).rank())
