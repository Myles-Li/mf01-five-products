"""Small square, local initial forms. Coordinates z,u,l,t have weights 1,1,2,3."""
from flint import fmpq_mpoly_ctx,ctx,fmpq_mat,fmpq
from math import comb
from square28 import coeff,weight
ctx.threads=1
W=(1,1,2,3)
def leading():
    R=fmpq_mpoly_ctx.get(('z','u','l','t'))
    z,u,l,t=R.gens();zero=z*0;unit=zero+1
    f=[sum((comb(11,j-i)*comb(13,i)*(z-u)**(j-i)*(-z-u)**i for i in range(j+1)),zero)for j in range(26)]
    inv=[unit]
    for j in range(1,4):inv.append(-sum(inv[i]*f[j-i]for i in range(j)))
    p=[unit,zero,l,t]
    for j in range(4,26):
        p.append(sum((28-i)*p[i]*sum(inv[k]*f[j-i-k]for k in range(4-i))for i in range(4))/(28-j))
    r=coeff(p[1:],2,14)
    G={j:sum(r[k]*r[j-4-k]for k in range(j-18,15))-p[j-4]for j in range(19,30)}
    return R,p,G
def equations():
    R,p,G=leading()
    z,u,l,t=R.gens()
    A,B,C,F,X=(G[i]for i in (20,22,24,25,27))
    V=4*t*A*C-3*t*B**2-20*A*X+10*B*F
    return [G[19],G[21],G[23]-2*t*A/5,A*t*V]
def local(D=11):
    # Express all low-weight relations in terms of p'_i, G_{20+i}, and G25 substituted for G23.
    R=fmpq_mpoly_ctx.get(tuple(['p'+str(i)for i in range(2,6+D)]+['g'+str(i) for i in (0,2,4,5,6,7,8,9)]))
    h=R.gens();zero=h[0]*0;unit=zero+1
    w=tuple(range(2,6+D))+(0,2,4,5,6,7,8,9)
    def tr(f,d=D):
        return R.from_dict({m:c for m,c in f.to_dict().items() if weight(m,w)<=d})
    def inv(a):
        X=unit/a.to_dict()[(0,)*len(w)]
        for i in range(5):X=tr(X*tr(2-X*a))
        return X
    P=[unit,zero,unit*2,zero,unit,zero]+list(h[:D+4])+[zero]*20
    def ev():
        X=P[:]
        for i in (0,1):
            Y=[unit]
            for j in range(1,19 if not i else 10):
                Y.append(tr(X[j]-sum(tr(Y[k]*Y[j-k])for k in range(1,j)))/2)
            if not i:S=Y
            X=Y
        return S,Y
    # f9, G17, G18 use S and B exact negative powers first.
    M=fmpq_mat([[fmpq(35,32),0,-fmpq(15,16)],[1,0,-1],[0,1,0]]).inv()
    for k in range(1,D+1):
        S,B=ev();F=[-2*B[9],-2*S[17],-2*S[18]]
        for i in range(3):P[3+i]-=tr(sum(M[i,j]*F[j]for j in range(3)),k)
    S,B=ev()
    assert not B[9] and not S[17] and not S[18]
    A,U,C,F,V,X,Y,Z=h[-8:]
    L=[A,zero,U-tr(B[2]*A)]
    L.append(tr(inv(B[2])*tr(F-B[5]*A-B[3]*L[2])))
    g23=L[3]+tr(B[3]*A)
    assert tr(g23,3)==A*h[1]*2/5
    G={24:C,25:F,26:V,27:X,28:Y,29:Z}
    def sq(H,k):
        return tr(sum((tr(H[i]*H[k-i])for i in range(max(0,k+1-len(H)),min(k+1,len(H)))),zero))
    E={i:tr(G[i]-sum(tr(B[i-20-j]*L[j])for j in range(max(0,i-28),4)))for i in range(24,30)}
    assert not E[25]
    J=[tr(sq(B,k)-S[k])for k in (10,11,13)]
    e=[tr(E[24+i]-tr(E[24]*B[i]))for i in (2,3,5)]
    q=[tr(sq(L,i)-tr(sq(L,0)*B[i]))for i in (2,3,5)]
    def cross(U,V):
        return [tr(U[(i+1)%3]*V[(i+2)%3]-U[(i+2)%3]*V[(i+1)%3])for i in range(3)]
    delta=tr(sum(tr(f*g)for f,g in zip(J,cross(e,q))))
    L=cross(J,e);N=cross(e,q);M=cross(q,J)
    res=[tr(4*L[i]*N[i]-M[i]**2)for i in range(3)]
    return w,[delta,*res],g23
if __name__=='__main__':
    w,H,g=local()
    for f in H:
        k=min((weight(m,w)for m in f.monoms()),default=999)
        print(k,len(f))
        if f:print(f.context().from_dict({m:c for m,c in f.to_dict().items()if weight(m,w)==k}).factor())
