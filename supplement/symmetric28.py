"""Local calculation in the two axial charts at infinity. Exact over Q.
Parameter t=p5 and Z. The variable for univariate evaluations is Z, t=h Z.
"""
from flint import fmpq,fmpq_poly,fmpq_mat,ctx
from math import comb
from tail28 import deriv
ctx.threads=1
def chart(U):
    if U==2:return 2,1,(1,3,4),(0,1,2),24,107
    if U==0:return 4,1,(1,2,3),(0,2,3),12,12
    raise ValueError
def values(a,U,D,centered=False):
    r,V,piv,idx,_,_=chart(U)
    b=28-a
    mat=fmpq_mat([[deriv(U,V,i)[j][0] for i in piv] for j in (9,17,18,19,21,25)])
    inv=(fmpq_mat([[mat[j,k] for k in range(3)] for j in idx])).inv()
    zero=fmpq_poly([])
    one=zero+1
    Z=fmpq_poly([0,1])
    pos=[j for j in range(6) if j not in idx]
    cf=[(-1)**i*comb(b-1,i)*Z**i for i in range(b)]
    if centered:
        assert a==14
        cf=[(-1)**(i//2)*comb(13,i//2)*Z**i if i%2==0 else zero for i in range(27)]
        b=len(cf)
    def evaluate(q,k):
        # the derivative is a multiple of x^(a-1)*(x-Z)^(b-1).
        gs=[one]
        for i in range(1,6):
            gs.append(q[i]*(32-i)/32-sum(gs[j]*cf[i-j] for j in range(i)))
        X=q+[sum((gs[j]*cf[i-j]).truncate(k+1) for j in range(max(0,i-b+1),6))*32/(32-i)
             if i<b+5 else zero for i in range(6,26)]
        def root(f,d):
            s=[f[0]]
            for j in range(1,d+1):
                s.append((f[j]-sum(s[l]*s[j-l] for l in range(1,j))).truncate(k+1)/2)
            return s
        S=root(X,16)
        B=root(S,8)
        def g(j):
            return (sum(S[i]*S[j-i] for i in range(j-16,17))-X[j]).truncate(k+1)
        d=[]
        for i in range(6):
            d.append((g(20+i)-sum(B[l]*d[i-l] for l in range(1,i+1))).truncate(k+1))
        return [sum(B[j]*B[9-j] for j in range(1,9))-S[9],g(17),g(18),g(19),d[1]-B[1]*d[0]/2,d[5]]
    outs=[]
    for h in range(D+1):
        q=[one,zero,one*U,zero,one*V,h*Z]
        for k in range(1,D+1):
            if all(k%r!=i%r for i in piv):continue
            F=evaluate(q,k)
            delta=inv*fmpq_mat([[-F[i][k]] for i in idx])
            for j,i in enumerate(piv):
                if k%r!=i%r:assert not delta[j,0]
                if delta[j,0]:q[i]=q[i]+Z**k*delta[j,0]
        F=evaluate(q,D)
        assert all(not F[i].truncate(D+1) for i in idx)
        assert all(F[i][k]==0 for i in pos for k in range(D+1) if k%r!=1)
        outs.append([F[i].truncate(D+1) for i in pos])
    return outs

def verify(a,U,centered=False):
    r,V,piv,idx,D,L=chart(U)
    if centered:D,L=(23,47) if U==2 else (9,4)
    out=values(a,U,D,centered)
    # Evaluate homogeneous terms f_{j,k}(1,h) at 0,...,k and interpolate
    # in h; then check remaining evaluations. Coefficients are exact.
    blocks={}
    L0=[]
    for j in range(3):
        L0.append(next((k for k in range(D+1) if any(v[j][k] for v in out)),D+1))
        for k in range(L0[-1],D+1,r):
            M=fmpq_mat([[h**i for i in range(k+1)] for h in range(k+1)])
            c=M.solve(fmpq_mat([[out[h][j][k]] for h in range(k+1)]))
            b=fmpq_poly([c[i,0] for i in range(k+1)])
            assert all(b(h)==out[h][j][k] for h in range(D+1))
            blocks[j,k]=b
            if centered:assert all(not b[i] for i in range(k+1) if (k-i)%2)
    basis=[(k,i) for k in range(int(centered),D+1,r) for i in range(k+1) if not centered or (k-i)%2==0]
    rows=[]
    for j in range(3):
        for m in range(0 if centered else r-1,D-L0[j]+1,r):
            for t in range(m+1):
                if centered and (m-t)%2:continue
                rows.append([blocks[j,k-m][i-t] if k-m>=L0[j] and i>=t else 0 for k,i in basis])
    rk=fmpq_mat(rows).rank()
    print('chart',U,'orders',L0,'rows cols rk dim',len(rows),len(basis),rk,len(basis)-rk,flush=True)
    assert len(basis)-rk==L
    return len(basis)-rk
if __name__=='__main__':
    for U in [0,2]:verify(9,U)

