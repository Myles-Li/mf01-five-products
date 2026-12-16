"""Extra jets over the global square curve at an endpoint of multiplicity four in M."""
from flint import fmpq_mpoly_ctx,ctx
from math import comb
from local14 import weight,mons
from square28 import coeff,sparse_local
ctx.threads=1
def special(j):
    R=fmpq_mpoly_ctx.get(('r','s','t','u'))
    r,s,t,u=R.gens()
    L=[r,s,t,u]
    A=4*j
    B=32-A
    k=coeff(L,2,A//2+4)
    v=coeff(L,4,9)
    h=sum(v[9-i]*(-1)**i*comb(B//4,i) for i in range(B//4+1))
    return k[-4:]+[h]
def N(i):
    if i<0:return 0
    return sum(i+1-2*j for j in range(i//2+1))
def calc(j,d,p=0):
    F=special(j)
    w=(1,2,3,4)
    y=sparse_local(F,d,w,p)
    b=j+1
    return y,N(d)-N(d-b),y[3]-(N(d)-N(d-b))
if __name__=='__main__':
    for j in [4,5]:
        y,n,d=calc(j,30,79)
        print(j,y[:4],n,d,flush=True)
        print([a-(i//2+1)+((i-j-1)//2+1 if i>=j+1 else 0) for i,a in enumerate(y[-1])])

