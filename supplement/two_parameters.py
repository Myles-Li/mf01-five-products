"""A two-parameter projection uniform in all endpoint choices.
Check homogeneous Macaulay rows of the lightest common special fibre.
"""
from fiber_core import *
from flint import nmod_mat
from math import prod
def base(n):
    w=tuple(i for i in range(1,n+1) if i not in (2,4))
    R=fmpq_mpoly_ctx.get(tuple("p"+str(i)for i in w))
    P=[R.constant(1)]+[R.gens()[w.index(i)] if i in w else R.constant(0) for i in range(1,32)]
    F=forms(P)[0]
    assert all(weight(m,w)==i for i,h in F.items()for m in h.monoms())
    return w,F
def by_degree(n,p=103,cap=58):
    w,F=base(n)
    by=[[]for _ in range(cap+1)]
    for t in mons(cap,w):by[weight(t,w)].append(t)
    data={i:[(t,int(v.p)*pow(int(v.q),-1,p)%p)for t,v in h.to_dict().items()]for i,h in F.items()}
    hist=[];stop=0
    for k,V in enumerate(by):
        ix={t:i for i,t in enumerate(V)}
        rows=sum(len(by[k-i]) for i in F if k>=i)
        A=nmod_mat(rows,len(V),p)
        pos=0
        for i,h in data.items():
            if i>k:continue
            for m in by[k-i]:
                for t,v in h:A[pos,ix[plus(t,m)]]=v
                pos+=1
        assert pos==rows
        r=A.rank()
        hist.append(len(V)-r)
        stop=stop+1 if r==len(V) else 0
        if stop==n:break
    assert stop==n
    print('universal',n,'prime',p,'through',len(hist)-1,'total',sum(hist),'last block',len(V),rows,flush=True)
    print('histogram',hist,flush=True)
    assert sum(hist)=={6:404,7:1301}[n]
    return hist
if __name__=='__main__':
    for n in (6,7):by_degree(n)

