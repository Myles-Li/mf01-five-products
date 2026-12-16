"""Check v != 0 with x^31 coefficient zero in the second normalization."""
from v169 import *

def verify(mode,k):
    from image_actions import actions,data as rel
    from functools import lru_cache
    t,weights,F,j,e,q=data(mode)
    name='../agent_gate/v169_'+mode+str(k)
    p,n,d,K,Z=rel(name)
    assert p==13 and n==len(weights) and d==7*k
    s=max(w for w in K if w%7==0)
    assert len(K[s])>0 and min(m[0] for m in K[s])>0
    print('no zero-first-coordinate candidate via weight',s,'rank',len(K[s]),flush=True)
    B,M=actions(name,weights)
    n=len(B);print('size',n,flush=True)
    I=nmod_mat([[1]+[0]*(n-1)],13)
    @lru_cache(None)
    def mon(m):
        for j,l in enumerate(m):
            if l:
                r=list(m);r[j]-=1
                return mon(tuple(r))*M[j]
        return I
    def act(P):
        r=nmod_mat(1,n,13)
        for m,v in P.to_dict().items():r+=mon(m[1:])*int(v)
        rows={B[0]:r}
        for m in B[1:]:
            for j,i in enumerate(m):
                if i:
                    a=list(m);a[j]-=1;a=tuple(a)
                    if a in rows:rows[m]=rows[a]*M[j];break
            assert m in rows
        return nmod_mat([rows[m].tolist()[0] for m in B],13)
    J,E,Q=[[act(p) for p in H] for H in (j,e,q)]
    D=J[0]*(E[1]*Q[2]-E[2]*Q[1])-J[1]*(E[0]*Q[2]-E[2]*Q[0])+J[2]*(E[0]*Q[1]-E[1]*Q[0])
    print('det rank',D.rank(),flush=True)
    C,z=D.nullspace()
    assert D*C==nmod_mat(n,n,13) and C.rank()==z
    ranks=[z]
    for l in range(1,17):
        C=M[-1]*C
        ranks.append(C.rank())
        if not ranks[-1]:break
    print('ranks of successive v powers on det kernel',ranks,flush=True)
    assert ranks[-1]==0
    if mode=='a0':assert n==392 and ranks==[36,30,24,20,16,13,10,8,6,4,2,0]
    elif mode=='t10':assert n==411 and ranks==[18,15,12,10,8,6,4,2,0]
    else:assert mode in ('t0','t2') and n==452 and ranks==[20,16,13,10,8,6,4,2,0]
if __name__=='__main__':
    verify('a0',5)
