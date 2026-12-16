"""Odd and even linear jets about the affine family q2=q2(q6), q4=1."""
from lastgate import forms
from even_tail13 import red,val
from flint import fmpq_mpoly_ctx,fmpq_mat,fmpq

def jets():
    T=fmpq_mpoly_ctx.get(('c','e'));c,e=T.gens();o=0*c;I=o+1
    P=[I,o,8*c/7,o,I,o,c]+[o]*25
    def values(P):
        F,L,j,m,q=forms(P)
        return [F[i] for i in (9,17,21,25,19)]+[w[i]for i in (1,2)for w in (j,m,q)]+[F[18],j[0],m[0],q[0]]
    def co(V,w,n):return [y[n,w]for y in V]
    def cder(k):
        H=P[:];H[k]+=e
        return values(H)
    C=cder(2)
    P[2]-=c**3*C[11][3,0]/C[11][0,1]
    A=values(P)
    assert not any(co(A,0,1)[11:]) and not A[11][3,0]
    L={k:cder(k)for k in (2,3,5,7,8,9,10,11,13,17,19)}
    def col(k,n=0):return co(L[k],1,n)
    def eliminate_even(V):
        t=col(2)
        return [u-v*V[11]/t[11]for u,v in zip(V[12:],t[12:])]
    rows=[co(A,0,3)[12:],eliminate_even(col(8,1)),eliminate_even(col(10))]
    basis=[col(5),col(9),[x+y for x,y in zip(col(13),col(17))],col(3,1)]
    M=fmpq_mat(basis).transpose()
    Mi=fmpq_mat([v[:4] for v in basis]).transpose().inv()
    def odd(V):
        x=(-Mi*fmpq_mat([[a] for a in V[:4]]))
        return x.entries(),[a+b for a,b in zip(V,(M*x).entries())]
    x1,y1=odd(col(7,1))
    assert x1==[fmpq(8,7),fmpq(6,7),0,fmpq(8,7)] and not any(y1[8:11])
    assert not any((x+x1[3]*y)for x,y in zip(col(7)[4:8],col(3)[4:8]))
    # Residues at c^2 times q7, q11, and the q13 tail after f9,17,21,25.
    V=[sum(h)for h in zip(col(7,3),*[ [x*r for r in col(k,n)] for x,k,n in [(x1[0],5,2),(x1[1],9,2),(x1[3],3,3)]])]
    V2=[sum(h)for h in zip(col(7,2),*[ [x*r for r in col(k,n)] for x,k,n in [(x1[0],5,1),(x1[1],9,1),(x1[3],3,2)]])]
    cols=[]
    for f,h in [(V,V2),(col(11,1),col(11)),(col(13),[0*f for f in V])]:
        x,y=odd(f)
        cols.append((x[2],[a+x[3]*b for a,b in zip(h[4:8],col(3)[4:8])],y[8:11]))
    return rows,cols
if __name__=='__main__':
    rows,cols=jets()
    print(rows)
    print('even',[[red(x/13)for x in rows[0]]]+[list(map(red,v))for v in rows[1:]])
    for b,u,w in cols:print(b,red(b),list(map(red,u)),list(map(red,w)))
