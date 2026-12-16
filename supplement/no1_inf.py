"""Two-variable boundary at p2=2,p4=1 with p1=0."""
from flint import fmpq_poly,fmpq_mat,ctx
from tail28 import deriv
from centered_system import coeffs
ctx.threads=1
def chart(a,b,D=25,U=2):
    # Variables p3 p5 p4 as functions of Z, p6 (weight 2).
    piv,eqs=((3,5,4),(0,1,2)) if U==2 else ((3,5,2),(0,3,2))
    M=fmpq_mat([[deriv(U,1,k)[(9,17,18,19,21,25)[j]][0] for k in piv] for j in eqs]).inv()
    one=fmpq_poly([1])
    zero=one*0
    z=fmpq_poly([0,1])
    cf=[z**j*v for j,v in enumerate(coeffs(a,b,25))]
    def eval_at(P,d):
        n=d+1
        qs=[one]
        for i in range(1,7):qs.append((P[i]*(32-i)/32-sum(qs[j]*cf[i-j] for j in range(i))).truncate(n))
        X=P+[sum(qs[j]*cf[i-j] for j in range(7)).truncate(n)*32/(32-i) for i in range(7,26)]
        def root(P,k):
            R=[one]
            for j in range(1,k+1):R.append((P[j]-sum(R[t]*R[j-t] for t in range(1,j))).truncate(n)/2)
            return R
        S=root(X,16)
        B=root(S,8)
        def G(i):
            return (sum(S[j]*S[i-j] for j in range(i-16,17))-X[i]).truncate(n)
        Q=[]
        for i in range(6):Q.append((G(i+20)-sum(Q[i-j]*B[j] for j in range(1,i+1))).truncate(n))
        return [sum(B[j]*B[9-j] for j in range(1,9))-S[9],G(17),G(18),G(19),Q[1],Q[5]]
    vals=[]
    for h in range(D//2+1):
        P=[one,zero,one*U,zero,one,zero,z*z*h]
        for d in range(1,D+1):
            f=eval_at(P,d)
            dx=M*fmpq_mat([[-f[j][d]] for j in eqs])
            for i,k in enumerate(piv):
                if (k-d)%2:assert not dx[i,0]
                P[k]=P[k]+z**d*dx[i,0]
        F=eval_at(P,D)
        assert all(not F[j].truncate(D+1) for j in eqs)
        vals.append([F[j] for j in range(6) if j not in eqs])
    return vals
def ranks(a,b,D=25,U=2):
    vals=chart(a,b,D,U)
    A={}
    for d in range(1,D+1):
        if (d-1)%(2 if U==2 else 4):
            assert all(f[d]==0 for r in vals for f in r)
            continue
        n=d//2+1
        H=fmpq_mat([[h**k for k in range(n)] for h in range(n)]).inv()
        co=H*fmpq_mat([[f[d] for f in r] for r in vals[:n]])
        for j in range(3):
            v=fmpq_poly([co[i,j] for i in range(n)])
            assert all(v(h)==r[j][d] for h,r in enumerate(vals))
            A[j,d]=v
    basis=[(d,k) for d in (range(1,D+1,2) if U==2 else range(3,D+1,4)) for k in range(d//2+1)]
    rows=[]
    for j in range(3):
        for m in (range(0,D,2) if U==2 else range(2,D,4)):
            for b in range(m//2+1):
                row=[A[j,d-m][k-b] if k>=b and d>=m else 0 for d,k in basis]
                if any(row):rows.append(row)
    rk=fmpq_mat(rows).rank()
    return len(rows),len(basis),rk,len(basis)-rk
if __name__=='__main__':
    print(ranks(10,17,25))
