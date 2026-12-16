"""Finite 169, cubic-square boundary, symbolic jets in F13."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lastgate import forms,nmod_mpoly_ctx
from agent_gate.finite169 import base
if not __debug__:
    raise RuntimeError("enable assertions")

def verify():
    T=nmod_mpoly_ctx.get(('s','t','u','r'),13)
    s,t,u,r=T.gens()
    I=s*0+1
    o=s*0
    def P(xi=o,eta=o,K=o):
        # Terms of degree <=6 do not enter the monitored rows.
        N=[I,o,2*s+t,xi,s*s+2*s*t,eta-xi,t*s*s+K]
        return N+[o]*6+[-2*u*g for g in N]+[o]*12
    def obs(G):
        F,L,_,_,_=forms(G)
        return list(F.values())+[L[3],L[0],L[2]]
    W=obs(P())
    assert all(not f.subs({'t':0}) for f in W)
    assert not W[2]
    D=[]
    for k in (0,1,2,3):
        if k==0:
            row=[f.derivative(1).subs({'t':0}) for f in W]
        else:
            args=[r if i==k else o for i in range(1,4)]
            row=[f.derivative(3).subs({'t':0,'r':0}) for f in obs(P(*args))]
        D.append(row)
    rows=[list(w) for w in zip(*D)]
    assert rows[:3]==[
        [o,8*s**3+5*s**2,8*s**2,o],
        [s*u,(s+1)*s**6,-s**6,o],
        [o,-(s+1)*u,u,-s**6],
    ]
    assert all(not f for row in rows[4:] for f in row)
    assert (8*s**3+5*s**2)*(-s**6)-(8*s**2)*(s+1)*s**6==-3*s**9
    a,b=6*I,7*(s-1)
    for row in rows[:2]:
        assert row[0]*s**6+row[1]*a*u+row[2]*b*u==o
    # Terms quadratic in xi and eta carry u^2 and do not enter [u t^2].
    W1=obs(P(a*u*t,b*u*t))
    def term(f):
        return f.derivative(2).derivative(1).derivative(1).subs({'u':0,'t':0})/2
    Z=[term(g+(s**6-1)*f) for f,g in zip(W[4:7],W1[4:7])]
    assert Z==[10*s**8,7*s**10,8*s**9]
    G=P()
    G[7:32:2]=[x+r for x in G[7:32:2]]
    D=[f.derivative(3).subs({'t':0,'u':0,'r':0}) for f in obs(G)[4:7]]
    assert D==[12*I,11*s*s+7*s+12,7*s+12]
    assert D[0]*Z[2]-D[2]*Z[0]==10*s**8
    (x,y,z,v),H,C0,R=base(extra=True)
    for k,f in zip((3,4,11),D):
        assert R[k][3].compose(2*x,x*x,x*0,x*0)==f.compose(x,y*0,z*0,v*0)
    print("Odd rows",D,Z,"minor",D[0]*Z[2]-D[2]*Z[0])
if __name__=='__main__':
    verify()
