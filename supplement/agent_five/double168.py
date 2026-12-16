"""MF-01 (12,14), quartic L and first two coordinates of pi(L^2) zero.
Run in MF-01 with tmp/deps on PYTHONPATH.  Weight zero is implicit.
"""
from pathlib import Path
import subprocess
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from recurrence168 import recover, prod, conv, root, write13
from flint import nmod_mpoly_ctx, ctx
ctx.threads=1
if not __debug__:
    raise RuntimeError("Enable assertions")
wt=(1,1,2,3,4,5,7,13,19)
names=tuple("pabcdfvug")
exponents=(0,6,7,8)
weights=(7,9,17,18,19,20,21,22,23,24,25,15,16,17,18,19,20,23,30)


def system():
    R=nmod_mpoly_ctx.get(names,13)
    p,a,b,c,d,f,v,u,g=R.gens()
    O=0*p
    h=[p**0,a,b,c,d,f,O,O]
    B=root(h,5)
    q=B[1]/2
    r=(B[2]-q*q)/2
    s=(B[3]-2*q*r)/2
    L=[p,q*p,r*p,s*p]                 # L/gamma
    T=[O]+prod(B,L,3)

    def coefficient(i):
        return 2*(3-i)*h[i]+sum(((7+2*i-3*j)*T[j]*h[i-j]
                                   for j in range(1,min(i+1,len(T)))),O)

    # At i=7, R_7 has coefficient zero. The other unknown coefficients
    # in the three equations have nonzero constant pivots.
    m=-coefficient(5)/2
    k=m-conv(B,L,4)
    T=[O]+prod(B,L+[k],5)             # R_0,...,R_6
    h[6]=coefficient(6)/6
    h[7]=coefficient(7)/8
    C=[coefficient(i) for i in range(8)]
    assert C[5:]==[O,O,O]
    W=prod(h,h,7)
    P=W+[O]*5+[-u*x for x in W]+[O]*12
    P[19]-=g
    H=root(P,16)
    B=root(H,8)
    assert H[:8]==h
    G=[conv(H,H,i)-P[i] for i in range(26)]
    J=[conv(B,B,i)-H[i] for i in (9,10,11)]
    K=2*r*s-q*r*r-2*q*q*s-B[5]+q*B[4]
    high=[W[7]-v,J[0],G[17],G[18],G[19]]
    high.extend(G[i]-g*T[i-19] for i in range(20,26))
    eq,psi,A,V,_=recover(W,H,C,L,m)
    assert V[0]==p**0 and V[1]==W[1]
    rows=[eq[i] for i in range(15,21)]+[v*H[16]-g*C[4]]
    M=(v*A[0]+psi)*J[2]-(v*A[1]+psi*W[1])*J[1]
    polys=high+rows+[K*M]
    assert len(polys)==len(weights)
    for i,F in zip(weights,polys):
        assert F and all(sum(x*y for x,y in zip(wt,m))==i for m in F.monoms())
    return polys


def replay(exe=None):
    if exe is None:
        exe=HERE/"dblwatch.exe"
    path=HERE/"double168.in"
    polys=system()
    write13(str(path),polys,wt)
    # write13 omits p, whose exponent the reducer recovers by homogeneity.
    assert [names[i] for i in exponents]==list("pvug")
    assert [wt[i] for i in exponents]==[1,7,13,19]
    assert wt[1:]==(1,2,3,4,5,7,13,19)
    args=[exe,path,"8","35","1","123457dj","2","uv:60"]
    z=subprocess.run(args,capture_output=True,text=True,check=True,
                     creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0))
    print(z.stdout, end="")
    out=z.stdout.splitlines()
    assert "pass 0 new 67 terms 123742 first 15" in out
    # watch168.hpp prints 'a' for its unit at index 0. Here this symbol is p.
    assert out[-1]=="zero at 32 exponents (a,v,u,g) 0 0 1 1"
    print("Verified u*gamma=0, contrary to this chart.")


if __name__=="__main__":
    replay(sys.argv[1] if len(sys.argv)>1 else None)

