"""Check the full 176 identity in four-parameter polynomial arithmetic."""
from global176 import *
from ordinary27_columns import columns
from verify_ordinary27_linear import determinant
from itertools import combinations
if not __debug__:raise RuntimeError('enable assertions')
def provenance():
    from extra176 import extras
    xx=extras()
    alpha=3*(3*e-z*d)*h[15]-6*z*e*h[14]
    assert xx[28]==g*fn[3]-alpha*delta
    ctx,mm,C0,F0,L0,j0,eta0,q0=columns(2)
    red=[[m[0]]+m[2:]for m in mm[:4]+mm[5:]]
    red[4][0]=L0[2]
    for sel in combinations(range(8),4):
        y=determinant([red[i]for i in sel])
        if not y:continue
        div=[min(t[i]for t in y.monoms())for i in (0,5,6)]
        if y==xx[9]*z**div[0]*e**div[1]*g**div[2]:
            print('Exact 25-weight minor',sel,'powers (z,e,g)',div,flush=True)
            return sel,div
    raise AssertionError('unidentified extra row')
def check(cert,power,level=1):
    data=[{}for _ in range(90)]
    ww=[w+v for w in blocks+wextra for v in weights]
    dd=set()
    with (here/cert).open()as f:
        for row in f:
            k,n,jj,A,B,D,l,v=map(int,row.split())
            assert k==0 and 0<=jj<len(ww) and 1<=v<13 and min(A,B,D,l)>=0
            assert level or l==0
            Z=n-ww[jj]-A-2*B-4*D-5*l
            assert Z>=0
            key=Z,A,B,0,D,0,0
            mp=data[jj]
            mp[key]=(mp.get(key,0)+v)%13
            dd.add(n)
    assert len(dd)==1
    n=dd.pop()
    assert (level,power,n) in [(1,11,61),(0,0,48)]
    target=[nil]*9
    for jj,(w,v)in enumerate(vectors(level)):
        assert w==ww[jj]
        p=T.from_dict(data[jj])
        if p:
            for k in range(9):target[k]+=p*v[k]
        if jj%9==8:print('After block',jj//9+1,'term counts',[len(x)for x in target],flush=True)
    assert jj==89
    if level:assert target[0]==z**6 and not any(target[1:])
    else:
        make=prepare(True,0)[-1]
        assert target==[z**42*x for x in make(g)[0]]
    print('Identity verified. Homogeneous target',n,'H power',power,'dehomogenized vector',target,flush=True)
if __name__=='__main__':
    import sys
    if '--provenance' in sys.argv:provenance()
    else:
        check('edge176.cert',0,0)
        check('unit176.cert',11)
