"""Uniform projection to p2,p4. Degree bound on a nonzero annihilator
from nested monomial matrices after deleting a prescribed set of columns.
"""
from lastgate import *
from square28 import coeff
from pathlib import Path
from math import comb
if not __debug__:raise RuntimeError('enable assertions')
def square12():
    R=fmpq_mpoly_ctx.get(('r','s','t'))
    r,s,t=R.gens()
    f=coeffs(13,15,26)
    v=[R.constant(1),2*r,2*s+r*r,2*t+2*r*s,s*s+2*r*t]
    p=[sum(f[i-j]*v[j] for j in range(i+1))for i in range(5)]
    assert p[1]==2*r-2 and p[2]==r*r-4*r+2*s-11
    S=s-p[2]/2
    U=p[4].compose(r,S,t)
    assert 4*U==r**4-38*r*r+8*(r-2)*t+16*r-147
    g=coeffs(7,8,9)
    X=[g[i]+r*g[i-1]+(s*g[i-2] if i>=2 else 0)+(t*g[i-3]if i>=3 else 0)for i in range(1,10)]
    H=coeff(X,2,9)[9].compose(r,S,t)
    V=H.resultant(U,2)
    assert V.degrees()==(12,0,0) and V(2,0,0) and V.gcd(V.derivative(0)).is_constant()
    print("12 square roots, distinct p1",flush=True)
def even13():
    T,w,P=inputs(13,13,(1,2,3,4,5,7))
    F=forms(P)[0]
    h=F[18]
    assert all(not f for i,f in F.items()if i!=18)
    c,=T.gens()
    assert -8*h==c**3+5200*c**2+1810432*c+132321280
    assert h.gcd(h.derivative(0)).is_constant()
    print("3 even roots, distinct p6",flush=True)
def degree(a,b,verbose=False):
    n=33-a-b
    R,w,P=inputs(a,b,(2,4))
    F=forms(P)[0]
    G=sum(P[1::2])
    assert all(weight(m,w)<=n for m in G.monoms())
    path=f'tmp/plane-{a}-{b}.txt';write(path,F,w,103)
    D=86 if n==7 else 79
    text=run(path,w,D,1,'allrank')
    H=[int(t.split()[2])for t in text.splitlines() if 'dim_bound' in t]
    assert len(H)==D+1
    if verbose:print(H,flush=True)
    B=[] if n==6 else list(range(12)) if a==12 else [0,6,12]
    assert H[D]==len(B)
    # k-weight rows added from the degree-k submatrix telescope.
    wt=sum(H[:D])-D*len(B)+sum(B)
    print('pair',a,b,'cap',D,'last upper',H[D],'sum',sum(H[:D]),'deleted weights',sum(B),'weighted bound',wt,flush=True)
    return wt
if __name__=='__main__':
    square12();even13()
    for a,b in ([(i,27-i)for i in range(10,14)]+[(12,14),(13,13)]):
        degree(a,b)

