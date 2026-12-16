"""Finite 169 with reduction M=(y^2+t)(y^2+s)^2."""
from pathlib import Path
import sys
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.finite169 import base,det,gcd_all,minors
from verify_ordinary27_zero import root
if not __debug__:
    raise RuntimeError("enable assertions")

def even_pair(t,s,infinity=False):
    # X = y^2. ascending X coefficients
    o=t*0
    I=o+1
    def mul(A,B):
        v=[o]*(len(A)+len(B)-1)
        for i,x in enumerate(A):
            for j,y in enumerate(B):
                v[i+j]+=x*y
        return v
    S=[s,I]
    for _ in range(7):
        S=mul(S,[t,I])
    R=[o]+[(comb(13,i)//13)*((0 if infinity else (-1)**(13-i))-t**(13-i)) for i in range(1,13)]
    N=mul(mul([t,I],[s,I]),[s,I])
    def rem(F):
        F=F[:]
        while len(F)>=len(S):
            k=len(F)-len(S)
            v=F[-1]
            for i,x in enumerate(S):
                F[k+i]-=v*x
            assert not F[-1]
            F.pop()
        return F
    Z0=rem([o]*13+[I])
    Z1=rem(mul(R,N))
    assert Z0[7]==(t-s)**6
    Z=[z1*Z0[7]-z0*Z1[7] for z0,z1 in zip(Z0,Z1)]
    BN=root(S[::-1],4)
    r=Z[6]
    l=Z[5]-BN[1]*r
    return r,l,BN[1]

def verify():
    (t,s,c,u),H,C0,F=base(extra=True)
    I=t*0+1
    def sub(f):
        return f.compose(t+2*s,s*s+2*t*s,t*s*s,u)
    assert not sub(H)
    j,e,q=map(sub,C0)
    assert j==3*(t-s)**5 and e==(t+1)**13 and not q
    rows=[[sub(f) for f in w[:5]]for w in F]
    high=rows[:5]
    derivL1,B5,B3=rows[-3:]
    avoid=(t+1)*(s+1)*(t-s)*t
    p=t**3+12*t*t+9*t+9
    val=7*t*t+6*t+3
    def cut(f):
        while f:
            g=avoid.gcd(f)
            if g.is_constant():
                break
            f=f//g
        return f
    def solve(R):
        ff=list(map(cut,minors(R)))
        return ff,gcd_all([ff[0].resultant(f,1) for f in ff if f])
    regular=high+[[e*di-j*de for di,de in zip(rows[i],rows[i+1])] for i in (5,8)]
    assert solve(regular)[1]==I
    Fp=high+[derivL1]
    ff,G=solve(Fp)
    assert G==t**3*(t+7)*(t+8)*p
    assert all(p(i,0,0,0) for i in range(13))
    assert gcd_all([f.subs({'a':5}) for f in ff])==s+9
    assert gcd_all([f.subs({'a':6}) for f in ff])==s+7
    assert ff[4]%p==2*(t*t*s+5*t*t+t+6*s+8)
    assert (t*t+6).gcd(p)==I
    assert not ff[4].compose(t,val,c,u)%p
    print("Nonzero root excluded. Small-root resultant gcd",G.factor())
    R,S,B6=even_pair(t,s)
    extra=[e*R*(R*m-S*n)-(2*S-B6*R)*(S*e2-R*e3) for m,n,e2,e3 in zip(B3,B5,rows[6],rows[9])]
    for ts,ss,mod in [(5*I,4*I,t),(t,val,p)]:
        def at(f):
            return f.compose(ts,ss,c,u)%mod
        for omit in (3,4):
            a=det([[at(v) for v in w[:omit]+w[omit+1:]] for w in high[:4]])%mod
            assert a.gcd(mod)==I
        M=det([[at(v) for v in w] for w in high[:4]+[extra]])%mod
        assert M.gcd(mod)==I
        print("t,s",ts,ss,"R,S",at(R),at(S),"last minor",M)
    # Square boundary t=0. Now no quantities involving 1/t are used.
    def at0(f):
        return f.subs({'a':0})
    assert gcd_all([at0(f)for f in minors(regular)])==s**6
    assert all(not at0(row[4]) for row in Fp)
    assert gcd_all([at0(f)for f in minors([row[:4]for row in Fp])])==s**9
    print("Square boundary: only column y^13 N survives.")
if __name__=='__main__':
    verify()
