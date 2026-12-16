"""Two quadratic clusters, endpoint multiplicities 10 and 18."""
from flint import fmpq_mpoly_ctx,ctx
from math import comb
from local14 import weight
from square28 import sparse_local,coeff
from special_even import N
ctx.threads=1
def equations():
    R=fmpq_mpoly_ctx.get(('r','s','u','v'))
    r,s,u,v=R.gens()
    A,B=[r,s],[u,v]
    def binom(a,j):return comb(a,j) if a>=0 else (-1)**j*comb(-a+j-1,j)
    U,V=coeff(A,4,9),coeff(B,4,9)
    f=sum(U[i]*V[j]*(-1)**(9-i-j)*binom(5-j,9-i-j) for i in range(10) for j in range(10-i))
    y=coeff(A,2,8)
    z=coeff(B,2,12)
    return [y[7],y[8],z[11],z[12],f]
def calc(D,p=0):
    F=equations()
    w=(1,2,1,2)
    a=sparse_local(F,D,w,p)
    j=min(weight(t,w) for t in F[-1].monoms())
    dims=[max(0,i+1)-max(0,i+1-j) for i in range(D+1)]
    return a[:4],j,a[3]-sum(dims),[x-y for x,y in zip(a[-1],dims)]
if __name__=='__main__':
    print(calc(21,79))

