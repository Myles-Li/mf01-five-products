"""Local characteristic-zero implicit elimination. Arrays are indexed by
total weighted order, each slot a homogeneous polynomial on the free variables.
"""
from flint import fmpq_mpoly_ctx,fmpq,fmpq_mat,ctx
from math import comb
from centered_system import coeffs
from local14 import weight
ctx.threads=1
def chart(a,large,D,six=False,check_tail=False,modulus=0,tilt=0):
    b=26-a
    half=2 if a==13 else 1
    if large:
        w=(half,1)
        T=fmpq_mpoly_ctx.get(('z','t'))
        Z,t=T.gens()
        p0=[1,0,20,100,100,1000,2500,0]
        piv=[3,4,5,6]
        free={7:(1,t)}
    else:
        w=(half,2,3)
        T=fmpq_mpoly_ctx.get(('z','l','t'))
        Z,l,t=T.gens()
        p0=[1,0,2,0,1,0,0,0]
        piv=[3,4,5]
        free={6:(2,l),7:(3,t)}
    if modulus:
        from flint import nmod_mpoly_ctx,nmod_mat
        T=nmod_mpoly_ctx.get(T.names(),modulus)
        if large: Z,t=T.gens();free={7:(1,t)}
        else: Z,l,t=T.gens();free={6:(2,l),7:(3,t)}
    zero=T.constant(0);one=T.constant(1)
    mx=29 if check_tail else 25
    cf=coeffs(a,b,mx)
    if tilt:
        assert a==12 and half==1
        h=fmpq(tilt,32)
        cf=[sum(comb(a-1,k-j)*comb(b-1,j)*(1-h)**(k-j)*(-1-h)**j
                for j in range(k+1))for k in range(mx+1)]
        if modulus:cf=[int(c.p)*pow(int(c.q),-1,modulus)%modulus for c in cf]
    def blanks(n):return [[zero]*(n+1) for _ in range(mx+1)]
    def bases(n):return [blanks(n) for _ in range(3)]
    def evalstep(arr,d):
        P,S,B=arr
        Q=[]
        for i in range(mx+1):
            val=zero
            for j in range(min(i,8)):
                delta=i-j
                if not cf[delta] or d<delta or delta%half:continue
                # Q is reconstructed externally from the known p_i.
                aa=zero
                for h in range(j+1):
                    l=j-h
                    if not invcf[l] or d<delta+l:continue
                    aa+=P[h][d-delta-l]*(32-h)*invcf[l]*Z**(l//half)
                val+=aa*cf[delta]*Z**(delta//half)
            if i>=8:P[i][d]=val/(32-i)
        for X,Y,N in [(P,S,19),(S,B,9)]:
            Y[0][d]=X[0][d]
            for k in range(1,N+1):
                # coefficient of the exact fractional root at global index k.
                r=zero
                for j in range(1,k):
                    if j*2>k:break
                    p=sum((Y[j][s]*Y[k-j][d-s] for s in range(d+1)
                           if Y[j][s] and Y[k-j][d-s]),zero)
                    r+=p*(1 if k==j*2 else 2)
                Y[k][d]=(X[k][d]-r)/2
        return [B[9][d],S[17][d],S[18][d]]+([S[19][d]] if large else [])
    invcf=[1]
    for k in range(1,8):invcf.append(-sum(invcf[i]*cf[k-i] for i in range(k)))
    def initial(n):
        arr=bases(n)
        for i,y in enumerate(p0):arr[0][i][0]=one*y
        assert all(not v for v in evalstep(arr,0))
        return arr
    slopes=[]
    for i in piv:
        A=initial(1)
        A[0][i][1]=one
        slopes.append([f.to_dict().get((0,)*len(w),0) for f in evalstep(A,1)])
    H=(nmod_mat(slopes,modulus) if modulus else fmpq_mat(slopes)).transpose().inv()
    arr=initial(D)
    P,S,B=arr
    for i,(d,f) in free.items():P[i][d]=f
    for d in range(1,D+1):
        f=evalstep(arr,d)
        for i,k in enumerate(piv):P[k][d]=-sum((int(H[i,j]) if modulus else H[i,j])*q for j,q in enumerate(f))
        assert not any(evalstep(arr,d))
    if large:assert P[4][1].derivative(1)
    # Build G=S_poly^2-P, retaining weights 17 through 25. At L=0
    # the last test is G25-B1*G24. B1=p1/4=0.
    residual=[]
    for k in [*range(17,24),25]:
        g=zero
        for d in range(D+1):
            r=sum((S[j][s]*S[k-j][d-s] for j in range(k-16,17)
                   for s in range(d+1) if S[j][s] and S[k-j][d-s]),zero)
            g+=r-P[k][d]
        if k<19+int(large):assert not g
        else:residual.append(g)
    for X in arr:
        for row in X:
            for d,h in enumerate(row):
                if h:assert all(weight(t,w)==d for t in h.monoms())
    if check_tail:
        for k in range(20,30):
            for d in range(min(D+1,14 if large else 15)):
                r=sum((S[j][s]*S[k-j][d-s] for j in range(k-16,17)
                     for s in range(d+1) if S[j][s] and S[k-j][d-s]),zero)
                assert r==P[k][d],(k,d)
    if six:
        # G25-coefficients after division by B. B_7=0.
        def trunc(h):return T.from_dict({m:c for m,c in h.to_dict().items() if weight(m,w)<=D})
        g=dict(zip([*range(20,24),25],residual[-5:]))
        b=[sum(row) for row in B[:6]]
        ls=[]
        for j in range(4):
            ls.append(trunc(g[20+j]-sum(ls[i]*b[j-i] for i in range(j))))
        R=[ls[1],trunc(g[25]-sum(ls[i]*b[5-i] for i in range(4)))]
        if not large:R.insert(0,residual[0])
        return R,w
    return residual,w
if __name__=='__main__':
    from special_bal14 import sparse_odd
    from square28 import sparse_local
    for large,d in [(True,18),(False,25)]:
        F,w=chart(13,large,d)
        F=[f for f in F if f]
        print('orders',[(len(f),min(weight(t,w) for t in f.monoms())) for f in F])
        if large:print(sparse_local(F,d,w))
        else:print(sparse_odd(F,d,w,(0,0,1)))
