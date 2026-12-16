"""k=1. Postprocess one selected adjugate row against the seven existing RHS columns.
No computation of the full Hankel determinant is attempted here.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from flint import nmod_poly, nmod_mat
from itertools import combinations
from math import comb
from random import Random
if not __debug__:raise RuntimeError("enable assertions")
q=nmod_poly([0,1],13)
I=q**0;O=q*0

def det(M,mod):
    if len(M)==1:return M[0][0]%mod
    return sum(((-1)**i*f*det([r[:i]+r[i+1:]for r in M[1:]],mod)for i,f in enumerate(M[0])if f),O)%mod

def weighted(moments,D):
    m,t,a,c,e,g,s=[f%D for f in moments]
    v=m*t%D
    z2=t*t%D
    return (t,a,v,c*v%D,(2*z2*z2+q*v*v)%D,e*v*v%D,g*v*v*t%D)

def factors(D,moments):
    """Return a descending sequence of annihilator factors. M(f) must use a common raw adjugate row."""
    if not D or D.modulus()!=13:raise ValueError('nonzero univariate polynomial mod 13 required')
    if len(moments)!=7:raise ValueError('need all seven columns, in the original order')
    D=D*pow(int(D[D.degree()]),-1,13)
    if not D.degree():return [('unit',D)]
    m,t,a,c,e,g,s=[f%D for f in moments]
    cache=[]
    def test(name,f):
        nonlocal D
        D=D.gcd(f)
        cache.append((name,D))
        return not D.degree()
    if test('quadratic',m*s-t*t):return cache
    t,a,b,c,d,e,g=weighted(moments,D)
    Q=[I,a,b,c,d,e]
    powt=[I]
    for i in range(15):powt.append(-t*powt[-1]%D)
    P=[sum((v*comb(15,i-j)*powt[i-j]for j,v in enumerate(Q)if 0<=i-j<=15),O)%D for i in range(33)]
    P[6]=(P[6]+g)%D
    P[19]=(P[19]+2*g*powt[13])%D
    # The constant reverse coefficient remains 1 even if all seven reconstructed coordinates are zero.
    def conv(X,Y,j):
        return sum((X[i]*Y[j-i]for i in range(max(0,j+1-len(Y)),min(len(X),j+1))),O)%D
    def root(x,n):
        y=[I]
        for i in range(1,n+1):y.append(((x[i]-conv(y,y,i))*7)%D)
        return y
    S=root(P,16)
    B=root(S,8)
    G={i:(conv(S,S,i)-P[i])%D for i in range(17,30)}
    J={i:(conv(B,B,i)-S[i])%D for i in range(9,14)}
    L=[]
    for i in range(4):L.append((G[20+i]-conv(L,B,i))%D)
    E={i:(G[i]-conv(L,B,i-20))%D for i in range(24,30)}
    cb=B[1]*7%D
    for key,f in [(9,J[9]),(17,G[17]),(18,G[18]),(19,G[19]),(21,L[1]-cb*L[0]),(25,E[25]-B[1]*E[24])]:
        if test('F'+str(key),f):return cache
    def proj(h):
        r=[(h[i]-h[0]*B[i])%D for i in range(6)]
        return [r[2],r[3],(r[5]-cb*r[4])%D]
    j=[J[10],J[11],(J[13]-cb*J[12])%D]
    eta=proj([E[i]for i in range(24,30)])
    ell=proj([conv(L,L,i)for i in range(6)])
    trio=[[4*x%D,-4*y%D,z%D]for x,y,z in zip(j,eta,ell,strict=True)]
    if test('det',det(trio,D)):return cache
    full=[]
    for row in trio:full.extend((row+[O],[O]+row))
    for i,block in enumerate(combinations(full,4)):
        if test('minor'+str(i),det(list(block),D)):return cache
    return cache

def verify():
    # At the actual high-row point, q=1 and (1,Z,za,zc,ze,g,Z^2)=(1,8,4,11,4,10,12).
    w=[1,8,4,11,4,10,12]
    for v in range(1,13):
        M=[I*(x*v)for x in w]
        d=factors((q-1)**2,M)
        assert d[-1][0]=='det' and d[-1][1]==I
        assert d[-2][0]=='F25' and d[-2][1]==q-1
    # A second special root has a completely vanishing adjugate. It must survive every operation.
    for v in range(1,13):
        M=[(q-5)*(v*x)for x in w]
        d=factors((q-1)*(q-5),M)
        assert d[-1][1]==q-5
    f=q**2+2
    assert all(f(i) for i in range(13))
    H=(q-1)*f
    M=[f*x for x in w]
    assert factors(H,M)[-1][1]==f
    # Low-dimensional check of the rank argument at specializations with multiple rank defects.
    rand=Random(132180)
    for defect in [1,2,3]:
        for _ in range(70):
            r=5
            v=[rand.randrange(1,13)for _ in range(defect)]
            lst=[]
            for a in range(7):
                f=rand.randrange(13)
                b=[rand.randrange(13)for _ in range(r-defect)]
                b+=[v[i]*f%13 for i in range(defect)]
                C=[[int(i==j and i<r-defect)for j in range(r)]for i in range(r)]
                for i in range(r):C[i][-1]=b[i]
                x=int(nmod_mat(C,13).det())
                assert x==(v[0]*f%13 if defect==1 else 0)
    print('Multiplicity, collapse and projection checks OK')

if __name__=='__main__':verify()
