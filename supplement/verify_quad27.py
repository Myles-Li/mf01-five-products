"""Endpoint sum 27: nonsymmetric quadratic times square at infinity."""
from frob_square import (nmod_mpoly_ctx,quad_obst,quad_delta,quad_lambda,
                         determinant,product_poly)
from verify_square27_unit import coeff
from even_tail13 import red
from math import comb

if not __debug__:
    raise RuntimeError('enable assertions')


def inputs():
    for a in (10,11,12):
        f=[coeff(a,i) for i in range(7)]
        assert [red(f[i][25]) for i in [1,2]]=={10:[6,7],11:[3,8],12:[1,2]}[a]
        assert [red(f[i][24]) for i in [1,2]]=={10:[9,11],11:[12,10],12:[0,0]}[a]
        assert red(f[0][13])==11
        assert all(not red(f[0][j]) for j in range(1,26) if j!=13)
        if a==12:
            assert all(not red(g[j]) for i,g in enumerate(f) for j in range(14+i,25))
        else:
            assert red(f[1][25]*f[2][24]-f[1][24]*f[2][25])!=0
    print('common high tail directions checked')


def cols(b,t,case):
    o=0*t
    I=o+1
    F,j,E,S,M,proj,last=quad_obst(I,b,t,o,'direct')
    W=[o if k%2 or not k else -(comb(13,k//2)//13)*t**(13-k//2)
       for k in range(25)]
    K=product_poly(W,M)
    if case=='collision':
        s=2*b+11
        p=b*b+2*b+7
        def polar(k):
            r=product_poly(S,S)
            for _ in range(k):
                q=[o]*(len(r)-1)
                for i in range(len(q)-1,-1,-1):
                    q[i]=(r[i+1]+(q[i+1]*s if i+1<len(q) else o))%p
                assert not (q[0]*s+r[0])%p
                r=q
            return r
        f=[[o]*26+[I],[o]*25+[I],[o]*13+M,K,polar(9),polar(10)]
    else:
        f=[[o]*i+[I]for i in ([26,27,25,24] if case=='zero' else [26,27,25])]
        f.extend([[o]*13+M,K])
    H,L,_=zip(*(proj(v) for v in f))
    H=[list(r) for r in zip(*H)]
    if len(f)==6:
        v=[(-1)**k*determinant([r[:k]+r[k+1:]for r in H])for k in range(6)]
        return F,quad_delta(j,E,L,last,v)
    return F,j,E,H,L,last


def regular():
    T=nmod_mpoly_ctx.get(('b','t'),13)
    b,t=T.gens()
    F,j,E,H,L,last=cols(b,t,'regular')
    C=(b-t)**2+t
    K=determinant(H)
    R=t**16*C**6
    assert K and not K%R
    d=K//R
    g=F.resultant(d,1)
    for v in quad_lambda(H)[:2]:
        g=g.gcd(F.resultant(quad_delta(j,E,L,last,v),1))
    assert g==b**4
    assert F.resultant(C,1)==3*b*b*(b*b+2*b+7)
    assert not (F-(2*b-2)*t-2*b*b)%C
    print('regular quadratic and collision resultant checked')


def exceptions():
    T=nmod_mpoly_ctx.get(('b',),13)
    x,=T.gens()
    F,d=cols(0*x,x,'zero')
    assert F==11*x*(x**3+x*x+9*x+10)
    assert d%F==3*x**3+3*x**2+x and d.gcd(F)==x
    F,d=cols(x,3*x+11,'collision')
    s,p=2*x+11,x*x+2*x+7
    assert not (s*s+3*x+11)%p and not (s*s+s+x)%p
    assert not F%p and d%p==8*x+4 and d.gcd(p)==1
    print('six-column tests at zero and collision checked')


if __name__=='__main__':
    inputs()
    regular()
    exceptions()

