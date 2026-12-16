"""Local jets at a fourth power for sum 28. The full-rank problem is separate."""
from layer_forms import forms
from local14 import mons,weight
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,nmod_mat,fmpq_mat
from math import comb
def local28(a,p):
    b=28-a
    A=a+(-a)%4
    B=32-A
    m,n=A-a,B-b
    ys=forms(a,b,p)
    R=ys[9].context()
    y=R.gens()
    # M monic quartic, x^m*(x-1)^n*(1+sum r_i/x^i+sum s_j/(x-1)^j)
    def part(i,j,k):
        return (-1)**(i+j-k)*comb(j,k-i) if i<=k<=i+j else 0
    def H(k):
        return (R.constant(1)*part(m,n,k) +sum(y[i-1]*part(m-i,n,k) for i in range(1,m+1))
                +sum(y[m+j-1]*part(m,n-j,k) for j in range(1,n+1)))
    q=[((27+i)*H(i-1)-(a+i)*H(i))/32 for i in reversed(range(5))]
    q[-1]+=y[-1]
    return [f.compose(*q) for f in ys.values()],tuple(range(1,m+1))+tuple(range(1,n+1))+(min(A,B)//2+1,)

def inputs(F,w,D):
    basis=sorted(mons(D,w),key=lambda t:weight(t,w))
    index={v:i for i,v in enumerate(basis)}
    for f in F:
        vals=[(i,c,weight(i,w)) for i,c in f.to_dict().items() if weight(i,w)<=D]
        if not vals:continue
        k=min(r for _,_,r in vals)
        for t in mons(D-k,w):
            s=D-weight(t,w)
            yield {index[tuple(x+y for x,y in zip(i,t))]:c for i,c,r in vals if r<=s}

if __name__=='__main__':
    f,w=local28(9,127)
    print('weights',w,'orders',[min(weight(i,w) for i in h.monoms()) for h in f])
    print([(D,sum(1 for _ in mons(D,w))) for D in range(10,26)])
