"""A common projective section for the four order-sum-27 pairs."""
from lastgate import *
from functools import lru_cache
@lru_cache(None)
def slice_system(a,b,k=1,t=0):
    R,w,P=inputs(a,b)
    W=tuple(i for i in w if i!=4)
    T=fmpq_mpoly_ctx.get(tuple('p'+str(i)for i in W))
    V=list(T.gens())
    V.insert(3,k*V[1]**2+t)
    return T,W,[h.compose(*V)for h in P]
def measure(a,b,D=85,p=103,k=1,t=0):
    S,w,P=slice_system(a,b,k,t)
    F=forms(P)[0]
    path=f'tmp/sc{a}-{b}-{p}.txt'
    write(path,F,w,p)
    return run(path,w,D)
if __name__=='__main__':
    for a in range(10,14):
        print(a,measure(a,27-a,81)[-600:],flush=True)
