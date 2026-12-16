"""Direct homogeneous Macaulay ranks for 3- and 2-parameter projections."""
from cut176 import T,z,a,b,c,d,e,g,nil,cut,nine,degree,nmod_mpoly_ctx
from flint import nmod_mat
from functools import lru_cache
if not __debug__:raise RuntimeError('enable assertions')

@lru_cache(None)
def mons(wt,k):
    if k<0:return []
    if not wt:return [()] if not k else []
    return [(i,)+t for i in range(k//wt[0]+1) for t in mons(wt[1:],k-i*wt[0])]

def macrank(top,wt,weight):
    cols=mons(wt,weight)
    ix={k:i for i,k in enumerate(cols)}
    rows=[]
    for w,f in top:
        if w>weight:continue
        terms=[(m,int(v))for m,v in f.to_dict().items()]
        for shift in mons(wt,weight-w):
            row=[0]*len(ix)
            for m,v in terms:
                n=tuple(x+y for x,y in zip(m,shift))
                row[ix[n]]=v
            rows.append(row)
    return len(cols)-(nmod_mat(rows,13).rank() if rows else 0)

def check(n):
    names=('z','a','c','d')[-n:]
    wt=(1,1,3,4)[-n:]
    R=nmod_mpoly_ctx.get(names,13)
    A,C,D=R.gens()[-3:]
    Z=0*A if n==3 else R.gens()[0]
    vv=[Z,A,-2*A*A,C,D,0*A,0*A]
    vv[5]=(e-cut).compose(*vv)
    polys=[(degree(f),f.compose(*vv)) for f in nine[:8]]
    assert all(sum(x*y for x,y in zip(m,wt))==w for w,r in polys for m in r.monoms())
    end=24 if n==3 else 32
    vals=[macrank(polys,wt,k)for k in range(end+4)]
    print('Remaining unknowns',names,'weighted Hilbert function',vals,'total',sum(vals),flush=True)
    assert vals[-4:]==[0]*4
    assert sum(vals)==(155 if n==3 else 2387)

if __name__=='__main__':
    check(3)
    check(4)
