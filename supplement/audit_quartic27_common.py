"""Independent check using integers mod 169, then dual numbers over F_13.
In the dual computation the two components are constant and linear in z.
No FLINT or project imports.
"""
from math import comb
from fractions import Fraction
if not __debug__:raise RuntimeError("enable assertions")


def columns(a):
    # Monomial elimination using P(0)=0, P(1)=unknown, derivatives at 1.
    # Construct P0 from a beta integral. Other columns from zero endpoint values.
    b=27-a
    p=[Fraction(0)]*33
    for j in range(b):
        p[j+a]=Fraction(26*comb(b-1,j)*(-1)**(b-1-j),j+a)
    A=[[int(x.numerator*pow(x.denominator,-1,169)%169)for x in p]]
    for i in range(6):
        r=[0]*33
        for j in range(b+1):
            r[a+i+j]=comb(b,j)*(-1)**(b-j)
        for k,t in enumerate(A):
            r=[(u-r[26+k]*v)%169 for u,v in zip(r,t)]
        A.append(r)
    assert all(row[26:]==[int(i==j)for j in range(7)] for i,row in enumerate(A))
    return A


def F(A,w,m):
    r=[0]*33
    for i,s in enumerate(w):
        for j,t in enumerate(w):
            r[i+j]+=s*t
    return [(r[j]-sum(v*p[j] for v,p in zip(r[26:],A)))%m for j in range(26)]


def solve(M,b):
    rows=[u[:]+[v]for u,v in zip(M,b)]
    n=len(rows)
    for i in range(n):
        k=next(j for j in range(i,n)if rows[j][i]%13)
        rows[i],rows[k]=rows[k],rows[i]
        c=pow(rows[i][i],-1,13)
        rows[i]=[c*v%13 for v in rows[i]]
        for j in range(n):
            if j!=i:
                rows[j]=[(x-rows[j][i]*y)%13 for x,y in zip(rows[j],rows[i])]
    return [u[-1]for u in rows]


base=[6,1,6]+[0]*10+[1,-2,1,0]
def mixed(a):
    A=columns(a)
    n=25-a
    f=F(A,base,169)
    ids=list(range(13,26))+[12,11]
    assert all(f[i]%13==0 for i in ids)
    M=[]
    for k in range(n):
        w=base.copy()
        w[k]+=13
        v=F(A,w,169)
        M.append([(b-c)//13 for b,c in zip(v,f)])
    J=[[col[i] for col in M]for i in ids[:n]]
    v=solve(J,[-f[i]//13 for i in ids[:n]])
    u=base.copy()
    for j,x in enumerate(v):u[j]+=13*x
    h=F(A,u,169)
    assert all(not h[i]for i in ids[:n])
    if a==11:assert (-h[11])%169==65 and h[10]==91
    if a==12:assert (-h[12])%169==91 and (-h[11])%169==104
    print(a,"mixed constants OK")
    return A,J


def dual(A,J):
    # Components w_(j,k) for z^j t^k, j=0,1 and 0<=k<=9.
    # Work with F12 in place of H12, as z^2=0. Only need that
    # H11 is a unit times F11 plus z times a multiple of F10.
    keys=[(j,k)for j in range(2)for k in range(10)]
    def trial(a):
        W={}
        values={}
        for j,k in keys:
            def prod(p,q):
                return sum(p.get((i,r),0)*q.get((j-i,k-r),0)
                           for i in range(j+1)for r in range(k+1))
            b={key:-v for key,v in a.items()}
            b[0,0]=2
            c=b.copy()
            c[0,0]=1
            c[0,1]=1-a.get((0,1),0)
            d={(1,i):b.get((0,i),0) for i in range(10)}
            d[0,0]=1
            w=[0]*13+[prod(c,d),-prod(b,d)+c.get((j-1,k),0),int((j,k)==(0,0)),int((j,k)==(1,0))]
            if (j,k)==(0,0): w=base.copy()
            W[j,k]=w
            def row():
                C=[0]*33
                for i in range(j+1):
                    for l in range(k+1):
                        r=W[i,l]
                        s=W[j-i,k-l]
                        for m,x in enumerate(r):
                            if x:
                                for n,y in enumerate(s): C[m+n]+=x*y
                return [(C[i]-sum(c*col[i] for c,col in zip(C[26:],A)))%13
                        for i in range(26)]
            if j or k:
                w[:13]=solve(J,[-v for v in row()[13:]])
            R=row()
            assert not any(R[13:])
            values[j,k]=R
        return values
    a={}
    for j,k in keys:
        if not k:continue
        R=trial(a)
        a[j,k-1]=R[j,k][12]  # d(F12/t)/da=-1
    R=trial(a)
    assert a[0,0]==a[1,0]==0 and a[0,7]==9
    assert all(not r[12]for r in R.values())
    for j,k in keys:
        if k<9:assert not R[j,k][11] and (j or not R[j,k][10])
    assert R[1,4][10]==1  # z times this term has z-degree two.
    assert R[0,9][11]==12 and R[0,4][9]==6
    assert all(not R[0,k][9]for k in range(4))
    print("dual z check: F11 coefficient -1 at t^9, F9 coefficient 6 at t^4")


if __name__=="__main__":
    mixed(10)
    mixed(11)
    dual(*mixed(12))

