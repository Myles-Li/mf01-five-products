import numpy as np
from flint import nmod_mat
def close(M,extras=None):
    assert M.dtype==np.int32 and len(M[0])<=1100
    U=M[-1]
    A=np.concatenate([((x[-3:]@U)-(U[-3:]@x))%13 for x in M[:-1]])
    def split(A):
        n=A.shape[1]
        R,r=nmod_mat(A.astype(int).tolist(),13).rref()
        T=np.asarray(R.tolist(),dtype=np.int32)[:r]
        p=T.astype(bool).argmax(axis=1)
        q=np.delete(np.arange(n),p)
        print("removed",r,"left",len(q))
        return p,q,T[:,q]
    ref=np.arange(len(U))
    while len(A):
        p,q,T=split(A)
        if not len(p):break
        def proj(B):return (B[:,q]-B[:,p]@T)%13
        A=np.concatenate([proj(x[p]+(T@x[q])%13)for x in M])
        M=[proj(x[q])for x in M]
        if extras is not None:extras[:]=[proj(x)for x in extras]
        ref=ref[q]
        A=A[A.any(axis=1)]
    return ref,M
if __name__=='__main__':
    ref,M=close(np.load("tmp/fixbact.npy").astype(np.int32))
    np.savez('tmp/closedb.npz',ref=ref,M=np.array(M).astype(np.uint8))
    for i in range(6):
        x=nmod_mat(M[i].astype(int).tolist(),13)
        print(i,x.rank(),(x**13).rank())
