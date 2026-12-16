"""The finite 169 chart over the algebraic closure of F_13.
Run with python -B from MF-01, tmp/deps on PYTHONPATH.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lastgate import forms,nmod_mpoly_ctx
if not __debug__:
    raise RuntimeError("enable assertions")

def det(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**j*c*det([row[:j]+row[j+1:] for row in M[1:]]) for j,c in enumerate(M[0]) if c)
def gcd_all(lst):
    d=lst[0]*0
    for f in lst:
        d=d.gcd(f)
    return d
def minors(rows):
    return [det([rows[i] for i in ids]) for ids in combinations(range(len(rows)),len(rows[0]))]
def base(extra=False):
    T=nmod_mpoly_ctx.get(('a','b','c','s'),13)
    a,b,c,s=T.gens()
    o=0*a
    I=o+1
    def poly():
        return [o]*32
    def add(A,u,p,d):
        # Add u*y^d*(y^2-1)^p, skipping the constant term.
        for i in range(p+1):
            if 2*i+d:
                A[32-2*i-d]+=u*comb(p,i)*(-1)**(p-i)
    P=poly()
    D=[poly() for _ in range(6)]
    add(D[0],I,14,1)
    add(D[1],I,13,1)
    add(D[2],I,0,13)
    add(D[3],I,12,1)
    for m,k in ((I,6),(a,4),(b,2),(c,0)):
        add(P,m,13,k)
        add(D[4],m,0,13+k)
        for i in range(2,14):
            t=comb(13,i)*comb(2*i,3)*(-1)**(13-i+3)
            assert t%13==0
            add(D[5],m*(t//13),0,2*i-3+k)
    G,_,J,E,Q=forms(P)
    H=G.pop(18)
    assert not any(G.values()) and not any(R[j] for R in (J,E,Q) for j in (1,2))
    C0=[J[0],E[0],Q[0]]
    cols=[]
    for dirn in D:
        data=[u+s*v for u,v in zip(P,dirn)]
        G,L,J,E,Q=forms(data)
        G.pop(18)
        assert list(G)==[9,17,19,21,25]
        obs=list(G.values())+[R[j] for j in (1,2) for R in (J,E,Q)]
        if extra:
            from verify_ordinary27_zero import root
            B=root(root(data,16),8)
            obs+=[L[3],B[3],B[5]]
        cols.append([f.derivative(3).subs({'s':0}) for f in obs])
    assert H==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
    return (a,b,c,s),H,C0,[list(row)for row in zip(*cols)]

def verify():
    (a,b,c,s),H,C0,rows=base()
    C=(-a**3-2*a*b)/7
    def sub(f):
        return f.compose(a,b,C,s)
    U=a+3
    delta=a*a+10*b
    assert 1+a+b+C==11*U*(a*a+10*a+2*b+2)
    assert [sub(f)for f in C0]==[0*a,9*U**13,0*a]
    assert not sub(H)
    assert not delta.compose(a,a*a/3,c,s)
    assert C.compose(a,a*a/3,c,s)==(a/3)**3
    def clean(f):
        while f:
            g=f.gcd(U*delta)
            if g.is_constant():
                break
            f=f//g
        return f
    for label,i in [('J',0),('Q',2)]:
        R=[list(map(sub,row)) for row in rows[:5]+[rows[5+i],rows[8+i]]]
        ff=[clean(f) for f in minors([row[:5] for row in R])]
        assert ff[0]
        A=gcd_all([ff[0].resultant(f,1) for f in ff[1:] if f])
        B=gcd_all([f.subs({'a':0})for f in ff])
        assert (A,B)==((a**2*U**4,1+0*a)if i==0 else (a**12,b**2))
        At=-(a*a+10*a+2)/2
        z=gcd_all(minors([[f.compose(a,At,c,s)for f in row]for row in R]))
        assert z==U**(15 if i==0 else 33)
        print(label,"Res_b gcd",A.factor(),"at a=0",B,"endpoint gcd",z.factor())
    print("Finite even M: the first factor requires U=0 or a triple root.")
if __name__=='__main__':
    verify()
