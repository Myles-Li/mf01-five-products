"""First-order obstruction at every finite nonzero-constant cubic square, contacts 13+13."""
from frob_square import square_obst,parallel,determinant,nmod_mpoly_ctx
from math import comb
if not __debug__:raise RuntimeError("enable assertions")

def coeffZ(f,k):
    T=f.context()
    return T.from_dict({(m[0],0,0):c for m,c in f.to_dict().items()if m[1]==k})
def poly_gcd(A,B,f):
    r,z,l=f.context().gens()
    while B:
        b=B.degrees()[1]
        while A and A.degrees()[1]>=b:
            a=A.degrees()[1]
            A=(coeffZ(B,b)*A-z**(a-b)*coeffZ(A,a)*B)%f
        A,B=B,A
    return A
def sys(rep=False):
    T=nmod_mpoly_ctx.get(('r','z','l'),13);r,z,l=T.gens();I=0*r+1
    a,b,c=(2+r,1+2*r,r) if rep else (I,r,-(1+2*r)/7)
    F,j,E,P,Q,X,Y,last=square_obst(a,b,c,z=z)
    assert not F
    d=parallel(E,j)
    assert d[0].gcd(d[1])==(r**13 if rep else I)
    assert P[0].gcd(P[1])==(r**13 if rep else (r+7)**13)
    h=P[0]*Q[1]-P[1]*Q[0]
    fs=[]
    for i in range(2):
        L=[u*Q[i]-v*P[i]for u,v in zip(X,Y)]
        fs.extend(parallel(E,last(L)))
    g=0*r
    for p in fs:g=g.gcd(h.resultant(p,1))
    print('repeated' if rep else 'linear','resultant degrees',[(f.degrees()[0],k)for f,k in g.factor()[1]])
    eqs=[u-l*v for u,v in zip(P,Q)]+parallel(E,last([u-l*v for u,v in zip(X,Y)]))
    return a,b,c,h,fs,g,P,Q,eqs
def check(rep=False):
    a,b,c,h,fs,g,P,Q,eqs=sys(rep)
    T=g.context();r,z,l=T.gens();I=r*0+1
    found=[]
    for f,k in g.factor()[1]:
        if not c%f:continue
        v=h%f
        for p in fs:v=poly_gcd(v,p%f,f)
        if v and v.degrees()[1]==0:continue
        assert not rep and v.degrees()[1]==1 and k==1
        n=f.degrees()[0]
        found.append(n)
        def inv(x):
            x=x%f
            assert x
            u,y=I,13**n-2
            while y:
                if y&1:u=(u*x)%f
                y>>=1;x=(x*x)%f
            return u
        Z=(-coeffZ(v,0)*inv(coeffZ(v,1)))%f
        assert Z and P[0]%f
        def ev(p):
            # Evaluate (r,z,l) in the one-variable residue field.
            powers=[{0:I},{0:I},{0:I}]
            A=0*r
            for m,x in p.to_dict().items():
                term=I*int(x)
                for i,k in enumerate(m):
                    if k not in powers[i]:
                        base=(r,Z,Lam)[i]
                        for j in range(len(powers[i]),k+1):
                            powers[i][j]=powers[i][j-1]*base%f
                    term=term*powers[i][k]%f
                A+=term
            return A%f
        Lam=I
        Lam=P[0]*inv(ev(Q[0]))%f
        assert Lam and not any(ev(p)for p in eqs)
        assert ev(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
        def conv(A,B,k):
            return sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),0*r)%f
        def product(A,B):return [conv(A,B,i)for i in range(len(A)+len(B)-1)]
        D=list(map(ev,(c,b,a,I)))
        M=product(D,D)
        invD=[inv(D[0])]
        for j in range(1,13):invD.append(-conv(D,invD,j)*invD[0]%f)
        A=[q/2 for q in invD]
        B8=[I]
        for i in range(1,9):B8.append(((D[3-i] if i<=3 else r*0)-conv(B8,B8,i))/2%f)
        def change(P):
            V=[r*0]
            for i in range(1,9):
                val=P[16-i] if i>=3 else r*0
                V.append((val/2-conv(V,B8,i))%f)
            return V,(2*conv(V,B8,9)-P[7])%f
        A0=A+[r*0]
        Fb=change([r*0]*13+[I])[1]
        dc=-change(A0)[1]*inv(Fb)%f
        B1,res=change(A+[dc])
        assert not res
        H=product(D,A)
        M1=[2*q for q in H[13:16]]+[r*0]*4
        M1=[(x+2*dc*y)%f for x,y in zip(M1,D+[r*0]*3)]
        U=4*c**26%f
        W=[0*r if k%2 or not k else I*int((-1)**(13-k//2)*comb(13,k//2)//13)*pow(inv(Z) if k>12 else Z,abs(6-k//2))%f for k in range(25)]
        Wm=product(W,M)
        A2=product(A,A)
        rhs=[(Lam*inv(U)*Wm[k]-(A2[k] if k<25 else r*0)-2*dc*A[k-13])%f for k in range(13,26)]
        B=[conv(A,rhs,i) for i in range(13)]
        V0=[];V1=[]
        for i in range(13):
            hh=r*0
            if i%2:
                j=i//2
                hh=(inv(Z)**(1+j)*((-1)**(12-j)*comb(12,j)))/(2*j+1)%f
            V0.append((U*A2[i]-Lam*Wm[i])%f)
            V1.append((U*2*conv(A,B,i)-Lam*(conv(W,M1,i)+hh))%f)
        # Project in the reduced polynomial square-root basis.
        def proj(V):
            L=[]
            for i in range(4):L.append((V[12-i]-conv(L,B8,i))%f)
            return [(L[1]-B8[1]/2*L[0])%f,(V[7]-conv(L,B8,5)-B8[1]*(V[8]-conv(L,B8,4)))%f],L
        val,L=proj(V0);G,L1=proj(V1)
        assert not any(B1[:3])
        L1[3]=(L1[3]-conv(L,B1,3))%f
        G[1]=(V1[7]-conv(L1,B8,5)-conv(L,B1,5)-B8[1]*(V1[8]-conv(L1,B8,4)-conv(L,B1,4)))%f
        assert not any(val)
        def pi(A):return [A[2],A[3],(A[5]-B8[1]/2*A[4])%f]
        def square(u,v):
            return pi([(conv(u,v,i)-u[0]*v[0]*B8[i])%f for i in range(6)])
        q=square(L,L);qp=[(2*y-L[0]**2*m)%f for y,m in zip(square(L,L1),pi(B1))]
        E=pi([0*r,0*r]+M[::-1])
        E1=pi([0*r,0*r]+M1[::-1])
        assert not any(w%f for w in parallel(E,q))
        G+=[(qp[i]-qp[0]*E[i]-q[0]*E1[i])%f for i in (1,2)]
        jac=[[ev(p.derivative(i))for i in range(3)]+[w] for p,w in zip(eqs,G)]
        df=determinant(jac)%f
        print("degree",n,"Jacobian rank check",bool(df), "norm",df.gcd(f).degrees(),flush=True)
        assert df
        from cross_jet13 import verify
        verify(f,Z,Lam,inv,df)
    assert sorted(found)==([] if rep else [5,46])
if __name__=='__main__':
    check(True)
    check()

