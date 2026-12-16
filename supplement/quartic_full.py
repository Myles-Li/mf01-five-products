"""Weighted local expansion at x^32+x^28, including p2.
Deform the three equations f9,f18,f19 to eliminate p5,p6,p7."""
from flint import fmpq_mpoly_ctx,fmpq_mat,fmpq,ctx
from math import comb
from local14 import weight
from module13 import det
ctx.threads=1
W=(2,1,2,3)
def chart(D):
    T=fmpq_mpoly_ctx.get(('z','u','a','v'))
    z,u,a,v=T.gens()
    O=T.constant(0);I=T.constant(1)
    # Slots store weighted homogeneous parts. Every global index d
    # has local weight congruent to d mod 4.
    def tr(f,k=D):
        return T.from_dict({m:c for m,c in f.to_dict().items() if weight(m,W)<=k})
    def op(x,y):return tr(x*y)
    def quad(X,n):
        H=[I]
        for j in range(1,n+1):H.append((X[j]-sum((op(H[i],H[j-i])for i in range(1,j)),O))/2)
        return H
    def sq(X,n):
        return sum((op(X[i],X[n-i])for i in range(max(0,n+1-len(X)),min(len(X),n+1))),O)
    def coeffs(Q):
        P=[I,u,a,v,I,*Q]
        F=[(-1)**i*comb(12,i)*z**i for i in range(13)]
        G=[I]
        for j in range(1,32):
            w=sum((op(G[k],F[(j-k)//2]) for k in range(min(j,8)) if (j-k)%2==0 and (j-k)//2<13),O)
            if j<=7:G.append(P[j]*(32-j)/32-w)
            else:P.append(w*32/(32-j))
        S=quad(P,16)
        B=quad(S,8)
        E={j:sq(S,j)-P[j]for j in range(17,30)}
        J={j:sq(B,j)-S[j]for j in range(9,14)}
        return S,B,E,J
    Q=[O,O,O]
    for d in range(1,D+1):
        if not d%4:continue
        S,B,G,J=coeffs(Q)
        def piece(f):return T.from_dict({m:c for m,c in f.to_dict().items()if weight(m,W)==d})
        if d%4==1:Q[0]-=piece(J[9])*8/3
        if d%4==2:Q[1]-=piece(G[18])*16/5
        if d%4==3:Q[2]-=piece(G[19])*16/5
    S,B,G,J=coeffs(Q)
    assert not J[9] and not G[18] and not G[19]
    L=[]
    for i in range(4):L.append(G[20+i]-sum((op(L[j],B[i-j])for j in range(i)),O))
    E={k:G[k]-sum((op(L[i],B[k-20-i])for i in range(max(0,k-28),4)),O) for k in range(24,30)}
    c=B[1]/2
    def pi(h,k):
        y=[h[k+i]-op(h[k],B[i])for i in range(6)]
        return [y[2],y[3],y[5]-op(c,y[4])]
    j=[J[10],J[11],J[13]-op(c,J[12])]
    e=pi(E,24)
    l=pi({i:sq(L,i)for i in range(6)},0)
    delta=sum((op(j[i],op(e[(i+1)%3],l[(i+2)%3])-op(e[(i+2)%3],l[(i+1)%3])) for i in range(3)),O)
    return [G[17],L[1]-op(c,L[0]),E[25]-op(B[1],E[24]),delta],Q
def initial(f):
    if not f:return f
    lo=min(weight(m,W)for m in f.monoms())
    return f.context().from_dict({m:c for m,c in f.to_dict().items()if weight(m,W)==lo})
if __name__=='__main__':
    F,Q=chart(10)
    for f in Q+F:print(initial(f).factor() if f else 0)
