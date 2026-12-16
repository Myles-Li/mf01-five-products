"""Independent construction of the six conditions by binomial series.
Exact rational polynomials; only then reduce the full equations modulo a prime.
"""
from math import comb
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,ctx
from layer_forms import forms
from local14 import local
ctx.threads=1
if not __debug__:raise RuntimeError("Enable assertions")

def analytic(a,b=None):
    if b is None:b=29-a
    R=fmpq_mpoly_ctx.get(tuple("q"+str(i+1) for i in range(33-a-b)))
    one=R.constant(1)
    zero=R.constant(0)
    X=[zero]*33
    for i,y in enumerate((one,)+R.gens()):
        for j in range(b):
            k=32-i-j
            X[k]+=y*32*((-1)**j*comb(b-1,j))/k
    # Direct binomial series in inverse x for the two root polynomials.
    def fractional(d):
        N=32//d
        s=[one]+[zero]*N
        term=[one]+[zero]*N
        for j in range(1,N+1):
            term=[zero]*j+[sum(term[t]*X[32-i+t] for t in range(j-1,i))
                           for i in range(j,N+1)]
            term=[v*(1-d*(j-1))/(d*j) for v in term]
            s=[v+w for v,w in zip(s,term)]
        return s[::-1]
    S=fractional(2)
    B=fractional(4)
    def coeff(F,k):
        return sum(F[j]*F[k-j] for j in range(k+1) if j<len(F) and k-j<len(F))
    J7=coeff(B,7)-S[7]
    G=[coeff(S,k)-X[k] for k in range(16)]
    L=[zero]*5
    for j in range(4,0,-1):
        L[j]=G[8+j]
        for k in range(9):G[k+j]-=B[k]*L[j]
    out={9:J7,17:G[15],18:G[14],19:G[13],
         21:L[3]-B[7]*L[4]/2,25:G[7]-B[7]*G[8]}
    assert out==forms(a,b)
    return out

def write(forms,p,path):
    with open(path,'w',encoding='ascii') as stream:
        print(p,6,file=stream)
        for k,F in forms.items():
            assert all(sum((j+1)*e for j,e in enumerate(t))<=k for t in F.monoms())
            d={t:int(c.p)*pow(int(c.q),-1,p)%p for t,c in F.to_dict().items()}
            print(k,len(d),file=stream)
            for t,c in d.items():print(*t,c,file=stream)

def coefficients(h,d,n):
    one=fmpq_poly([1])
    y=[one]
    for k in range(1,n+1):
        y.append(sum((j*(d+1)-d*k)*h.get(j,one*0)*y[k-j] for j in range(1,k+1))/(d*k))
    return y

def audit14(F):
    R=F[9].context()
    r,s,t,d=R.gens()
    # Differentiate x^14*(x-1)^15 * (x^3+(r+t-1)x^2+(s-r)x-s).
    # Q=[(29x-14)*H+x*(x-1)*H']/32 + d
    H=[-s,s-r,r+t-1,R.constant(1)]
    Q=[((29+j-1)*H[j-1] if j else 0)-(14+j)*H[j] for j in range(4)]
    q=[v/32 for v in Q[::-1]]
    q[-1]+=d
    L=[f.compose(*q) for f in F.values()]
    res=local(L,15,(1,2,1,9),0)
    print("special quotient: rows, columns, dimension",res)
    assert res==(414,494,161)
    z=fmpq_poly([0,1])
    y=coefficients({1:-z},2,9)
    c=sum((-1)**j*comb(4,j)*y[9-j] for j in range(5))
    u=c//(z**5)
    assert c==u*z**5 and u.degree()==4 and u.gcd(u.derivative()).degree()==0 and u(0)*u(1)!=0
    print("finite ordinary polynomial",u*65536)
    v=coefficients({1:1,2:z},2,9)[9]
    w=coefficients({2:1,4:z},2,18)[18]
    assert v==w and v.degree()==4 and v.gcd(v.derivative()).degree()==0
    assert v(0)!=0 and v(fmpq(1,4))==0
    print("boundary polynomial",v*65536)
    assert coefficients({1:z,2:1},2,9)[9][1]!=0
    print("PASS")

if __name__=="__main__":
    f=analytic(14)
    audit14(f)
    write(f,239,'tmp/audit14.txt')
