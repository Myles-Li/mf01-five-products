"""Polynomial reference sections over finite free algebras. See SECANTS168.md."""
from fixed_b168_extra import *
from math import comb
def references(R,b,kind):
    z,a,c,d,f,h,v,u=R.gens()
    O=a*0;I=a**0
    if kind=='cubic':
        return [(2,z),(3,O),(4,O),(5,O),(6,O)]
    if kind=='square':
        L=[comb(7,i)*(-z)**i for i in range(8)]
        D=[I]
        for j,t in enumerate([a,b,c],1):D.append(t-conv(L,D,j))
        H=prod(D,L,6)
        assert H[:4]==[I,a,b,c]
        return [(3,H[4]),(4,H[5]),(5,H[6]),(6,-z*D[3]**2),(7,z**13)]
    raise ValueError(kind)
def sections(B=1,kind='square'):
    T,F,(g,*rest)=fixed(B)
    R=nmod_mpoly_ctx.get(tuple('zacdfhvu'),13)
    vals=list(R.gens());z,a=vals[:2]; b=B*a*a
    F=[p.compose(*vals[1:]) for p in F[:5]]
    cols=[]
    for k,t in references(R,b,kind):
        pivot=vals[k]-t;vals[k]=t
        FF=[p.compose(*vals)for p in F]
        col=[(p-q)//pivot for p,q in zip(F,FF)]
        assert all(p-q==r*pivot for p,q,r in zip(F,FF,col))
        cols.append(col)
        F=FF
    assert not any(F[1:]) and not g.compose(*vals[1:])
    r=F[0]
    assert r.monoms()[0]==(r.degrees()[0],)+(0,)*7
    x=det(cols)%r
    l=[{}for _ in range(r.degrees()[0])]
    for m,co in x.terms():
        l[m[0]][m[1:]]=int(co)
    return [T.from_dict(t)for t in l if t]
if __name__=='__main__':
    R,F,_=augmented()
    for kind in ('square','cubic'):
        S=sections(kind=kind)
        print(kind,[len(x)for x in S])
        F+=S
    write13('tmp/secants.in',F,weights)
