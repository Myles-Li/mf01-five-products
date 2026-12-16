"""Independent reconstruction, quadratic multiplication table, and full matrix check."""
from flint import fmpq,ctx,fmpq_mpoly_ctx,nmod_mat
from math import comb
from hard_family import high
from depressed13 import reduced,univar,elim
from module13 import matrix,module_rows
from square28 import sparse_local
from local14 import local,mons
import sys
ctx.threads=1
if not __debug__:raise RuntimeError('Enable assertions')

def source():
    # Rebuild the input by collecting powers of x and integrate the H term.
    R,P,F=high()
    a,b,c,d,e,f,g=R.gens()
    X=[R.constant(0)]*33
    for i,n,y in [(0,16,R.constant(1)),(0,15,a),(0,14,b),(0,13,c),(1,13,f)]:
        for j in range(n+1):X[2*j+i]+=y*((-1)**(n-j)*comb(n,j))
    for j in range(13):X[2*j+1]+=g*(25*(-1)**(12-j)*comb(12,j))/(2*j+1)
    assert all(X[32-i]==y.subs({'D':0,'E':0}) for i,y in enumerate(P))
    def frac(q,n):
        B=[X[32]]
        for k in range(1,n+1):
            B.append(sum(((q+1)*i-q*k)*X[32-i]*B[k-i] for i in range(1,k+1))/(q*k))
        return B[::-1]
    S=frac(2,16);B=frac(4,8)
    def coef(P,i):return sum(P[j]*P[i-j] for j in range(i+1))
    G=[coef(S,k)-X[k] for k in range(16)]
    L={}
    for i in range(4,0,-1):
        L[i]=G[i+8]
        for j in range(9):G[i+j]-=L[i]*B[j]
    J=[coef(B,7)-S[7],G[15],G[14],G[13],L[3]-B[7]*L[4]/2,G[7]-B[7]*G[8]]
    assert [y.subs({'D':0,'E':0}) for y in F]==J
    assert J[0]==-21*a*a*f/64+3*(a*g+b*f)/8+12*g/23
    print("direct derivative and fractional power checks passed")
def exceptional():
    H,F=reduced(False)
    a,t,c,u=H.gens()
    P,Q,R,S,T=F
    assert S.derivative(3)==H.constant(1)*(-1)/8
    assert max(P.degrees()[3],R.degrees()[3])<=0
    Q+=8*S*Q.derivative(3)
    T+=8*S*T.derivative(3)
    L=[univar(elim(P,h,2)) for h in [Q,R,T]]
    assert [i.degree() for i in L]==[7,5,7]
    assert L[0].gcd(L[1]).gcd(L[2]).degree()==0
    print("f=0 excluded by three resultants")
def setup():
    H,F=reduced()
    W=[6,9,7,8,10]
    G=[]
    for w,f in zip(W,F):
        assert all(i+j+3*k+5*l<=w for i,j,k,l in f.monoms())
        G.append(H.from_dict({(i,w-i-j-3*k-5*l,k,l):v for (i,j,k,l),v in f.to_dict().items()}))
    for Y,D,w,expected in [(F,9,(1,6,3,6),(21,32,16)),(G,11,(1,1,3,4),(337,215,37))]:
        data=sparse_local(Y,D,w)
        assert data[:2]+(data[3],)==expected
        assert local(Y,D,w,0)==expected
        print("truncation",D,expected)
    return F,W
def raw(F,W,D,p):
    w=(1,1,3,5)
    B=list(mons(D,w))
    index={v:i for i,v in enumerate(B)}
    nr=sum(sum(1 for _ in mons(D-j,w)) for j in W)
    M=nmod_mat(nr,len(B),p)
    i=0
    for d,f in zip(W,F):
        data=[(t,int(v.p)*pow(int(v.q),-1,p)%p) for t,v in f.to_dict().items()]
        for a in mons(D-d,w):
            for b,v in data:M[i,index[tuple(x+y for x,y in zip(a,b))]]=v
            i+=1
    assert i==nr
    r=M.rank()
    print("full weighted layer",p,nr,len(B),r,len(B)-r)
    return len(B)-r
def run():
    source()
    exceptional()
    F,W=setup()
    _,M=matrix(module_rows(),24,1009)
    assert (M.nrows(),M.ncols(),M.rank())==(1042,788,735)
    print("module",1042,788,735,53,flush=True)
    if '--full' in sys.argv:assert raw(F,W,24,239)==53
if __name__=='__main__':run()
