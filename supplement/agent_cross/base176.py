"""Verify the 13 full unit identities after a=alpha*z, over arbitrary extensions."""
from cert176 import *
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')
R=nmod_mpoly_ctx.get(('z','b','d'),13)
z0,b0,d0=R.gens()
nil0=z0*0
def cert(alpha,eq):
    data=[{}for _ in eq]
    with (base/('base%d.cert'%alpha)).open()as f:
        for row in f:
            i,n,j,A,B,D,h,v=map(int,row.split())
            assert i==A==0 and n==(60 if alpha==10 else 50)
            assert 0<=j<len(eq) and min(B,D,h)>=0 and 1<=v<13
            Z=n-eq[j][0]-2*B-4*D-5*h
            assert Z>=0 and (Z,B,D)not in data[j]
            data[j][Z,B,D]=v
    target=[nil0]*9
    args=(z0,alpha*z0,b0,nil0,d0,nil0,nil0)
    for p,(_,v) in zip(data,eq):
        if not p:continue
        m=R.from_dict(p)
        for l in range(9):target[l]+=m*v[l].compose(*args)
    assert target[0]==1 and not any(target[1:])
    print('a =',alpha,'*z: weight',n,'verified',sum(map(len,data)),'terms and product vector',target,flush=True)
if __name__=='__main__':
    eq=list(raw(60))
    for alpha in range(13):cert(alpha,eq)
