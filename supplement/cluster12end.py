"""Local square conditions at P=(x^2-1)^16. M=M_4(x+1) M_2(x-1)."""
from flint import fmpq_mpoly_ctx,ctx
from math import comb
from square28 import coeff,sparse_local
from special_bal14 import sij
from joint12 import modlow
ctx.threads=1
def finite():
    R=fmpq_mpoly_ctx.get(('r','s','t','u','v'))
    r,s,t,u,v=R.gens()
    q=[r,s,t,u];w=[-r,v]
    U=coeff(q,4,9)
    V=coeff(w,4,9)
    j=sum(U[k]*V[h]*sij(h,k,9-k-h) for k in range(10) for h in range(10-k))
    return coeff(q,2,12)[-4:]+coeff(w,2,10)[-2:]+[j]
def data(d,p=0):
    fs=finite()
    w=(1,2,3,4,2)
    if p: fs=modlow(fs,w,d,p)
    y=sparse_local(fs,d,w,p)
    return y
if __name__=='__main__':
    print(data(21,1009))
