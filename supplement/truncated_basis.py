"""Compute a lower bound on a truncated quotient dimension.
For the certificate we verify the images of ALL monomial shifts of the
homogeneous inputs, independently of the critical-pair algorithm used to
select the projection. Only the final input can be inhomogeneous.
"""
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,ctx
from heapq import heappop,heappush
from time import perf_counter
from local14 import mons,weight
ctx.threads=1
def basis(F,w,D,order,p=0,trace=False,limit=300,laststep=True,audit=True):
    now=perf_counter()
    names=F[0].context().names()
    R=nmod_mpoly_ctx.get(names,p) if p else fmpq_mpoly_ctx.get(names)
    W=tuple(w[j] for j in order)
    def change(f):
        return R.from_dict({tuple(m[j] for j in order):(int(c.p)*pow(int(c.q),-1,p)%p if p else c)
                        for m,c in f.to_dict().items() if weight(m,w)<=D})
    # Use packed Python int keys for quick tests of divisibility and degree.
    # Every exponent is <=D<=60, radix=128, top bit reserved for borrows.
    n=len(w)
    assert 1<=D<64 and sorted(order)==list(range(n)) and (not audit or laststep)
    top=sum(64<<(7*j) for j in range(n))
    def key(m):
        s=0
        for y in m:s=(s<<7)+y
        return s
    deg={};exp={}
    by=[[] for _ in range(D+1)]
    for m in mons(D,W):
        e=key(m);d=weight(m,W)
        deg[e]=d;exp[e]=m;by[d].append(e)
    def add(A,c,B,mon):
        if not c:return
        d=D-deg[mon]
        for h,t in B:
            if h>d:break
            for i,b in t.items():
                v=A.get(i+mon,0)+c*b
                if p:v%=p
                if v:A[i+mon]=v
                else:A.pop(i+mon,None)
    def group(row):
        gs={}
        for k,v in row.items():gs.setdefault(deg[k],{})[k]=v
        return sorted(gs.items())
    def divides(i,j):return ((j-i)&top)==0
    T=[];M=[];pairs=[];covered={};count=0
    reducers={};cache={};generation={}
    def combine(row,c,source):
        for i,b in source.items():
            v=row.get(i,0)+c*b
            if p:v%=p
            if v:row[i]=v
            else:row.pop(i,None)
    def normal(i):
        nonlocal count
        if generation.get(i)==len(M):return cache[i]
        if i in cache:
            row=cache[i]
        else:
            j=reducers[i]
            row={}
            add(row,-1,T[j],i-M[j])
            del row[i]
        if any(j in reducers for j in row):
            row=reduce_row(row)
        cache[i]=row
        generation[i]=len(M)
        count+=1
        if count%1000==0 and perf_counter()-now>limit:raise TimeoutError()
        return row
    def reduce_row(row):
        a={}
        for j,b in row.items():
            if j in reducers:combine(a,b,normal(j))
            else:combine(a,1,{j:b})
        return a
    def make(row):
        row=reduce_row(row)
        if row:
            i=min(row,key=lambda k:(deg[k],-k))
            assert i not in reducers
            if row:
                b=pow(row[i],-1,p) if p else 1/row[i]
                t=group({k:(b*v%p if p else b*v) for k,v in row.items()})
                k=len(M)
                for j,e in enumerate(M):
                    m=tuple(max(a,b) for a,b in zip(exp[e],exp[i]))
                    l=key(m)
                    if l in deg:heappush(pairs,(deg[l],k,j,l))
                T.append(t);M.append(i)
                for d in range(D-deg[i]+1):
                    for j in by[d]:
                        reducers.setdefault(i+j,k)
                return
    def drain():
        while pairs:
            d,k,j,l=heappop(pairs)
            if len(covered)%100==0 and perf_counter()-now>limit:raise TimeoutError()
            if not any(divides(g,l) and (max(k,q),min(k,q)) in covered and
                         (max(j,q),min(j,q)) in covered for q,g in enumerate(M) if q!=j and q!=k):
                row={}
                add(row,1,T[j],l-M[j])
                add(row,-1,T[k],l-M[k])
                make(row)
            covered[k,j]=True
    for f in (F[:-1] if laststep else F):
        obj=change(f).to_dict()
        make({key(m):int(v) if p else v for m,v in obj.items() if v})
        drain()
        if trace:print(len(M),len(covered),count,round(perf_counter()-now,2),flush=True)
    if laststep:
        for d in range(D+1):
            for i in by[d]:
                if i in reducers:normal(i)
        if trace:print('prepared',len(cache),round(perf_counter()-now,2),flush=True)
        if audit:
            # Caches represent a linear map. Check directly that the matrix
            # is the identity on its output columns and kills the input rows.
            num=0
            for i in reducers:
                assert i in cache and generation[i]==len(M)
                assert all(k not in reducers and deg[k]==deg[i] for k in cache[i])
            for h in F[:-1]:
                vals=group({key(m):int(v) if p else v for m,v in change(h).to_dict().items() if v})
                assert len(vals)==1
                for d in range(D-vals[0][0]+1):
                    for m in by[d]:
                        row={}
                        add(row,1,vals,m)
                        assert not reduce_row(row)
                        num+=1
            if trace:print('checked input rows',num,round(perf_counter()-now,2),flush=True)
        g=group({key(m):int(v) if p else v for m,v in change(F[-1]).to_dict().items() if v})
        piv={}
        for d in range(D-g[0][0],-1,-1):
            for m in by[d]:
                if m in reducers:continue
                r={}
                add(r,1,g,m)
                r=reduce_row(r)
                while r:
                    i=min(r,key=lambda k:(deg[k],-k))
                    if i not in piv:
                        a=pow(r[i],-1,p) if p else 1/r[i]
                        piv[i]={k:(a*v%p if p else a*v) for k,v in r.items()}
                        break
                    combine(r,-r[i],piv[i])
            if trace and d%5==0: print("sources",d,len(piv),round(perf_counter()-now,2),flush=True)
            if perf_counter()-now>limit:raise TimeoutError()
        reducers.update(piv)
    dims=[sum(m not in reducers for m in g) for g in by]
    if trace:print('totals',len(deg),len(cache),sum(dims),flush=True)
    return sum(dims),dims,len(M),len(covered),count
if __name__=='__main__':
    from cluster12end import finite
    print(basis(finite(),(1,2,3,4,2),32,(4,3,2,1,0),1009,True))
