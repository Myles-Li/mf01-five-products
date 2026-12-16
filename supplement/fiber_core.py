"""A common small polynomial module for both remaining endpoint sums.
All pivots computed over Q and independent of the three retained coefficients.
"""
from functools import lru_cache
from flint import fmpq,fmpq_mpoly_ctx,ctx
from lastgate import forms,inputs
from local14 import weight,mons
from centered_system import system
from square28 import sparse_local
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
cases=((10,17),(11,16),(12,14),(13,13))
def add(dst,key,v):
    y=dst.get(key,0)+v
    if y:dst[key]=y
    elif key in dst:del dst[key]
def axpy(dst,c,src):
    for t,v in src.items():add(dst,t,c*v)
def plus(t,s):return tuple(i+j for i,j in zip(t,s))
def sub(t,s):return tuple(i-j for i,j in zip(t,s))
@lru_cache(None)
def head(n):
    w=tuple(i for i in (3,5,6,7) if i<=n)
    R=fmpq_mpoly_ctx.get(tuple('p'+str(i) for i in w))
    P=[R.constant(1)]+[R.gens()[w.index(i)] if i in w else R.constant(0) for i in range(1,32)]
    F=forms(P)[0]
    return R,w,F
@lru_cache(None)
def core(n):
    R,w,F=head(n)
    hi={6:21,7:30}[n];cap=hi+n
    by=[[]for i in range(cap+1)]
    for m in mons(cap,w):by[weight(m,w)].append(m)
    basis=[];rules={};hist=[]
    for k in range(cap+1):
        piv={}
        for i,f in F.items():
            if k<i:continue
            for t in by[k-i]:
                a={plus(t,m):v for m,v in f.to_dict().items()}
                b={(i,t):fmpq(1)}
                while a:
                    u=max(a)
                    if u not in piv:
                        inv=1/a[u]
                        piv[u]=({m:v*inv for m,v in a.items()},{m:v*inv for m,v in b.items()})
                        break
                    c=-a[u]
                    axpy(a,c,piv[u][0]);axpy(b,c,piv[u][1])
        for u in sorted(piv):
            a,b=piv[u]
            assert a.pop(u)==1
            for t in list(a):
                if t in piv:
                    c=-a.pop(t)
                    axpy(a,c,rules[t][0]);axpy(b,c,rules[t][1])
            assert all(m not in piv and m<u for m in a)
            # u + a = sum b * f. Check each coefficient from scratch.
            verify={u:fmpq(1)}
            axpy(verify,1,a)
            for (i,t),c in b.items():
                for m,v in F[i].to_dict().items():add(verify,plus(m,t),-c*v)
            assert not verify
            rules[u]=(a,b)
        keep=[u for u in by[k]if u not in piv]
        hist.append(len(keep));basis+=keep
    assert all(not j for j in hist[hi+1:]) and hist[hi] and len(basis)==(23 if n==6 else 60)
    assert all(tuple(c-int(j==i) for j,c in enumerate(m)) in basis for m in basis for i,v in enumerate(m)if v)
    assert sparse_local(list(F.values()),cap,w)[-1]==hist
    return w,basis,rules,hist
def verify_cases():
    for a,b in cases:
        n=33-a-b
        R,ww,P=inputs(a,b)
        F=forms(P)[0]
        assert list(F.values())==system(a,b,())[2]
        T,w,H=head(n)
        for i,h in F.items():
            q={}
            for t,v in h.to_dict().items():
                m=tuple(t[k-1] for k in w)
                assert weight(m,w)<=i
                if weight(m,w)==i:add(q,m,v)
            assert T.from_dict(q)==H[i]
        print('universal top checked',a,b,flush=True)
if __name__=='__main__':
    for n in (6,7):
        w,B,rules,hist=core(n)
        print(n,len(B),len(rules),hist,flush=True)
    verify_cases()
