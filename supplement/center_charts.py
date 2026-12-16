"""Two-parameter jets at special directions of the local (12,14) centre."""
from tangent_center import *
from flint import fmpq,fmpq_mat
from functools import lru_cache
@lru_cache(None)
def raw(D):
    return reduced(11+D)
def jets(case,D=6):
    order=(5,9,9,10,11)
    F=raw(D)
    T=fmpq_mpoly_ctx.get(('s','r'));s,r=T.gens();o=0*s;one=o+1
    if case==0:
        X=[o,one,r,o,o]
        piv=(0,3,4);eq=(0,1,3)
    elif case==1:
        X=[o,one,r-one,o,one/4]
        piv=(0,3,4);eq=(0,1,3)
    elif case==2:
        X=[o,r,o,o,one]
        piv=(0,3,2);eq=(0,4,3)
    zero=[h.to_dict().get((0,0),0) for h in X]
    O=[f.context().from_dict({m:c for m,c in f.to_dict().items() if weight(m,W)==k})for f,k in zip(F,order)]
    L=fmpq_mat([[O[i].derivative(j)(*zero) for j in piv]for i in eq])
    assert int(L.det().p)%103
    A=L.inv()
    def tr(f,k):return T.from_dict({m:c for m,c in f.to_dict().items()if sum(m)<=k})
    def val(k):
        if case==1:X[2]=r-one+tr(X[0]*X[0],k)/4
        @lru_cache(None)
        def mo(m):
            for i,y in enumerate(m):
                if y:
                    t=list(m);t[i]-=1
                    return tr(mo(tuple(t))*X[i],k)
            return one
        Y=[]
        for f,d in zip(F,order):
            u=[o]*(k+1)
            for m,c in f.to_dict().items():
                j=weight(m,W)-d
                if j<=k:u[j]+=c*mo(m)
            Y.append(tr(sum(s**j*h for j,h in enumerate(u)),k))
        return Y
    for k in range(1,D+1):
        y=val(k)
        for i,j in enumerate(piv):
            X[j]-=sum(A[i,h]*y[t]for h,t in enumerate(eq))
    Y=val(D)
    assert all(not Y[i] for i in eq)
    return [f for i,f in enumerate(Y) if i not in eq],X
if __name__=='__main__':
    for i in range(3):
        L,X=jets(i,6)
        for f in L:
            print(i,sorted(f.to_dict().items(),key=lambda h:sum(h[0]))[:6])
