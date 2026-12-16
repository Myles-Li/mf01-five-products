"""Compute the full local forms by weight at p4=1. Sparse homogeneous slots."""
from math import comb
from flint import fmpq_mpoly_ctx,ctx
from local14 import weight,mons
from quartic_full import W,initial
ctx.threads=1
def fast(D,asymmetric=False,resolve=False):
    T=fmpq_mpoly_ctx.get(('z','u','a','v'))
    z,u,a,v=T.gens()
    O=T.constant(0);I=T.constant(1)
    def empty():return [[O]*(D+1) for _ in range(30)]
    P,S,B,G,J,L,E,LL=[empty()for _ in range(8)]
    P[0][0]=P[4][0]=I
    P[1][1]=O if asymmetric else u;P[2][2]=a;P[3][3]=v
    def mul(X,Y,k):
        return sum((X[i]*Y[k-i]for i in range(k+1)if X[i] and Y[k-i]),O)
    def sq(X,n,k,m):
        return sum((mul(X[i],X[n-i],k)for i in range(max(0,n-m),min(m,n)+1)),O)
    # P_j for j>=8 from the given derivative. In the asymmetric case
    # u is the shift in the endpoint locations u-z,u+z after depressing P.
    coeff={}
    if asymmetric:
        f=[sum((comb(11,j-t)*comb(13,t)*(z-u)**(j-t)*(-z-u)**t for t in range(j+1)),O) for j in range(30)]
        inv=[I]
        for i in range(1,8):inv.append(-sum(inv[t]*f[i-t]for t in range(i)))
        for j in range(8,30):
            for i in range(8):coeff[i,j]=(32-i)*sum(inv[t]*f[j-i-t]for t in range(8-i))
    for j in range(8,30):
        if asymmetric:continue
        for i in range(j%2,8,2):
            coeff[i,j]=(32-i)*sum(comb(11+r,r)*comb(12,(j-i)//2-r)*(-1)**((j-i)//2-r) for r in range((7-i)//2+1))
    def evalstep(k):
        for j in range(8,30):
            if (j-k)%4:continue
            if resolve and j in (9,13,17):continue
            if asymmetric:P[j][k]=sum((P[i][k-j+i]*coeff[i,j]for i in range(8) if k>=j-i),O)/(32-j)
            else:P[j][k]=sum((P[i][k-j+i]*z**((j-i)//2)*coeff[i,j]for i in range(j%2,8,2) if k>=j-i),O)/(32-j)
        for X,Y,n in ((P,S,16),(S,B,8)):
            Y[0][k]=X[0][k]
            for j in range(1,n+1):
                if (j-k)%4:continue
                Y[j][k]=(X[j][k]-sum((mul(Y[i],Y[j-i],k)for i in range(1,j)),O))/2
        for j in range(9,14):
            if not (j-k)%4:J[j][k]=sq(B,j,k,8)-S[j][k]
        for j in range(17,30):
            if not (j-k)%4:G[j][k]=sq(S,j,k,16)-P[j][k]
    def laststep(k):
        for i in range(4):
            L[i][k]=G[20+i][k]-sum((mul(L[j],B[i-j],k) for j in range(i)),O)
        for i in range(24,30):
            E[i][k]=G[i][k]-sum((mul(L[j],B[i-20-j],k)for j in range(max(0,i-28),4)),O)
    if resolve:
        assert asymmetric
        from flint import fmpq_mat
        M=fmpq_mat([[48,-64,0,0],[40,-48,64,-128],[-15,16,-16,0],[11,-13,12,0]]).inv()*128
    for k in range(D+1):
        evalstep(k)
        if k%4==1 and resolve:
            laststep(k)
            f=[J[9][k],G[17][k],L[1][k],E[25][k]]
            for i,j in enumerate((5,9,13,17)):P[j][k]-=sum(M[i,r]*v for r,v in enumerate(f))
        elif k%4==1:P[5][k]-=J[9][k]*8/3
        if k%4==2:P[6][k]-=G[18][k]*16/5
        if k%4==3:P[7][k]-=G[19][k]*16/5
        if k%4:evalstep(k)
        assert not J[9][k] and not G[18][k] and not G[19][k]
        if resolve:
            laststep(k)
            assert not G[17][k] and not L[1][k] and not E[25][k]
    for k in range(D+1):
        if not resolve:laststep(k)
        for i in range(6):LL[i][k]=sq(L,i,k,3)
    def sm(X):return sum(X,O)
    def prod(X,Y):return [mul(X,Y,k)for k in range(D+1)]
    def sub(X,Y):return [x-y for x,y in zip(X,Y)]
    c=[x/2 for x in B[1]]
    def proj(V,j):
        return [V[2+j],V[3+j],sub(V[5+j],prod(c,V[4+j]))]
    def pi(V,i):return proj([sub(V[j+i],prod(V[i],B[j])) for j in range(6)],0)
    X=proj(J,8);Y=pi(E,24);Z=pi(LL,0)
    det=sum((sm(prod(X[i],sub(prod(Y[(i+1)%3],Z[(i+2)%3]),prod(Y[(i+2)%3],Z[(i+1)%3])))) for i in range(3)),O)
    H=[sm(G[17]),sm(sub(L[1],prod(c,L[0]))),sm(sub(E[25],prod(B[1],E[24]))),det]
    if resolve:
        for j in (9,13,17):
            H[(j-9)//4]=sm(P[j])-sum(sm(P[i])*coeff[i,j] for i in range(8))/(32-j)
    return H,[sm(P[j])for j in (5,6,7)]
def low(h):return min((weight(m,W)for m in h.monoms()),default=999)
def canonical(D):
    F,_=fast(D)
    A,B,C,H=F
    B+=A*3/4;C+=B/4-A*5/16
    C-=A*(initial(C)//initial(A))
    return [A,B,C,H]
if __name__=='__main__':
    F=canonical(22)
    print([(low(h),len(h))for h in F])

def homogeneous(H,d,p=103):
    from flint import nmod_mat
    cols=[m for m in mons(d,W)if weight(m,W)==d]
    ix={m:i for i,m in enumerate(cols)}
    shifts=[]
    for h in H:
        k=low(h)
        T=[(m,int(c.p)*pow(int(c.q),-1,p)%p)for m,c in h.to_dict().items()]
        assert all(weight(m,W)==k for m,_ in T)
        shifts.extend((m,T) for m in mons(d-k,W) if weight(m,W)==d-k)
    A=nmod_mat(len(shifts),len(cols),p)
    for i,(m,T) in enumerate(shifts):
        for t,c in T:A[i,ix[tuple(x+y for x,y in zip(t,m))]]=c
    r=A.rank()
    return len(cols)-r

def truncate(h,d):return h.context().from_dict({m:c for m,c in h.to_dict().items()if weight(m,W)<=d})
def reduce_at(X,H,k):
    T=X.context()
    src=initial(X)
    assert low(X)==k
    piv={}
    for i,h in enumerate(H):
        g=initial(h)
        j=low(g)
        terms=g.to_dict()
        for t in mons(k-j,W):
            if weight(t,W)!=k-j:continue
            row={tuple(a+b for a,b in zip(t,m)):c for m,c in terms.items()}
            sys={(i,t):1}
            while row:
                p=max(row)
                f=row[p]
                if p not in piv:
                    piv[p]=({m:c/f for m,c in row.items()},{m:c/f for m,c in sys.items()})
                    break
                for L,R in zip((row,sys),piv[p]):
                    for m,c in R.items():
                        e=L.get(m,0)-f*c
                        if e:L[m]=e
                        elif m in L:del L[m]
    row=src.to_dict();sys={}
    while row:
        p=max(row)
        if p not in piv:return None
        f=row[p]
        for L,R in zip((row,sys),piv[p]):
            for m,c in R.items():
                e=L.get(m,0)-f*c
                if e:L[m]=e
                elif m in L:del L[m]
    return [T.from_dict({t:c for (j,t),c in sys.items() if i==j})for i in range(len(H))]
def obstructions(D=30):
    A,B,C,H=canonical(D)
    for k in (18,22,26):
        if low(H)>k:continue
        M=reduce_at(H,(A,B,C),k)
        assert M is not None
        H=truncate(H+sum(m*truncate(f,D-k+low(f)) for m,f in zip(M,(A,B,C))),D)
        assert low(H)>k
    return [initial(f)for f in (A,B,C,H)]


