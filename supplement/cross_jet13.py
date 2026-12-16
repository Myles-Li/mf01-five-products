"""Independent 5 by 5 check in k[s]/s^2. Keep the cubic constant as a free variable."""
from math import comb
from frob_square import determinant
def verify(f,Z,Lambda,inv,expected):
    T=f.context();r,s,_=T.gens();o=0*r;I=o+1
    def red(x):return (x%f)%(s*s)
    def inverse(x):
        y=inv(x.subs({'z':0}))
        z=red(2*y-x*y**2)
        assert red(z*x)==I
        return z
    def mul(A,B):
        C=[o]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):C[i+j]+=a*b
        return [red(x)for x in C]
    def add(A,B):
        n=max(len(A),len(B))
        return [red(x+y) for x,y in zip(A+[o]*(n-len(A)),B+[o]*(n-len(B)))]
    def times(t,A):return [red(t*a)for a in A]
    def column(n):
        b,c,z,l,g=[x+(s if i==n else o)for i,x in enumerate([r,-(1+2*r)/7,Z,Lambda,o])]
        D=[c,b,I,I];N=mul(D,D)
        U=red(4*c**26)
        zi=inverse(z);W=[o]*25;H=[o]*13
        for j in range(1,13):
            W[2*j]=red((z if j<=6 else zi)**abs(6-j)*int((-1)**(13-j)*comb(13,j)//13))
        for j in range(6):
            H[2*j+1]=red((zi**(1+j)*int((-1)**(12-j)*comb(12,j)))/(2*j+1))
        # Solve 2 D A = 1 + g * (l/U W M - A^2)_{13:25} modulo x^13.
        # Forward substitution, followed by one correction (g^2=0).
        def solve(H):
            ans=[];ic=inverse(c)/2
            for i in range(13):
                y=H[i]-sum(2*D[k]*ans[i-k] for k in range(1,min(i,3)+1))
                ans.append(red(ic*y))
            return ans
        A0=solve([I]+[o]*12)
        N=add(N,times(2*g,mul(D,A0)[13:]))
        K=add(times(l*inverse(U),mul(W,N)),times(-I,mul(A0,A0)))
        A=solve(add([I]+[o]*12,times(g,K[13:26])))
        assert not any(red(x)for x in add(add(mul(times(2*I,D),A),[-I]),times(-g,K[13:26]))[:13])
        S=add([o]*13+D,times(g,A))
        G=add(times(U,mul(A,A)),times(-l,add(mul(W,N),times(g,H))))[:13]
        B=[o]*8+[I]
        for i in range(1,9):
            B[8-i]=red((S[16-i]-mul(B,B)[16-i])/2)
        F=red(mul(B,B)[7]-S[7])
        c0=B[7]/2
        L=[o]*5
        for i in range(4,0,-1):
            L[i]=G[8+i]
            G=add(G,times(-L[i],[o]*i+B))
        def pi(X):
            X=add(X,times(-X[8],B))
            return [X[6],X[5],red(X[3]-c0*X[4])]
        q=pi(mul(L,L))
        E=pi(N+[o,o])
        values=[F,red(L[3]-c0*L[4]),red(G[7]-B[7]*G[8])]
        values+=[red(q[i]-E[i]*q[0])for i in (1,2)]
        assert all(not v.subs({'z':0})for v in values)
        return [red(v.derivative(1))for v in values]
    C=[column(i) for i in range(5)]
    J=determinant(C)%f
    assert J and C[1][0]
    assert not (J+C[1][0]*expected)%f
    print("independent 5x5 determinant verified for degree",f.degrees()[0],flush=True)

