"""Exact first nonzero normal variations at the 13,14 residue families."""
from frob_square import *
from square28 import coeff
from flint import fmpq,fmpq_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')
def square():
    T=nmod_mpoly_ctx.get(('a','b','c'),13)
    a,b,c=T.gens();one=a*0+1
    S,J,E,P,Q,X,Y,last=square_obst(a,b,c)
    assert S==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
    assert 9*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)==a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    assert (a**3+2*a*b-7*(1+a+b))==(a+3)*(a*a+10*a+2*b+2)
    for a,b,c in curves():
        d,v,*_=tests(a,b,c)
        assert v and not (c**40)%v
        print('square chart',a,b,'gcd',v.factor())
    for a,b,c in inf_curves():
        F,j,E,P,Q,X,Y,last=square_obst(a,b,c,True)
        assert not F and c
        h=P[0]*Q[1]-P[1]*Q[0]
        for i in range(2):
            L=[r*Q[i]-s*P[i]for r,s in zip(X,Y)]
            E1=[r*Q[i]-s*P[i]for r,s in zip(E[0],E[1])]
            h=h.gcd(determinant([j,E1,last(L)]))
        assert h and not (c**13)%h
        print('square at infinity',h.factor(),flush=True)
def generic():
    T=nmod_mpoly_ctx.get(('a','t'),13);a,t=T.gens();one=0*a+1
    for inf in (False,True):
        U=one if inf else a;B=a if inf else -one-a
        F,j,E,K,L,last=quad_obst(U,B,t,one*(1-int(inf)))
        col=(B-t)**2+U**2*t
        R=t**10*col**6 if inf else a*t**2*(t+1)**14*(t+(a+1)**2)**6
        d=determinant(K)
        assert not d%R and d
        d=d//R
        f=F if inf else F//a
        assert F==(f if inf else a*f)
        h=f.resultant(d,1)
        for lm in quad_lambda(K)[:2]:
            h=h.gcd(f.resultant(quad_delta(j,E,L,last,lm),1))
        assert h==(a**4 if inf else a**4*(a+1))
        z=0 if inf else -1
        assert f.subs({'a':z}).gcd(d.subs({'a':z}))==t
        if not inf:
            assert f.compose(a,-(a+1)**2)==2*a**4*(a+1)**2*(a*a+a+2)
        else:
            assert f.resultant(col,1)==3*a*a*(a*a+2*a+7)
            assert f(0,-1)==2
            assert not (f-(2*a-2)*t-2*a*a)%col
            assert (a-1).gcd(a*a+2*a+7)==1
        print('quadratic times square','Z=0' if inf else 'Z=1',h.factor(),flush=True)
def deep_square():
    from inner13 import scaled
    Y=scaled()
    assert Y[:3]==[[5,9,6,6],[4,10,0,10],[8,3,9,5]]
    assert determinant([v[:3] for v in Y[:3]])%13==4
    for a,b,c in inf_curves():
        F,j,E,P,Q,X,Y,last=square_obst(a,b,c,'pair')
        assert not F
        h=P[0]*Q[1]-P[1]*Q[0]
        for i in range(2):
            L=[r*Q[i]-s*P[i]for r,s in zip(X,Y)]
            E1=[r*Q[i]-s*P[i]for r,s in zip(E[0],E[1])]
            h=h.gcd(determinant([j,E1,last(L)]))
        assert h==1
    R=nmod_mpoly_ctx.get(('t',),13)
    t,=R.gens();o=0*t;one=o+1
    for cc in (11,9):
        for k in (0,1):
            F,j,E,pr,V=square_obst(one,o,cc*one,'direct')
            assert not F
            P=[[o]*i+[one]+[o]*(12-i)for i in (12,11,10)]
            if k:P[2]=V
            Y=[pr(f)for f in P]
            W=[Y[(i+1)%3][0][0]*Y[(i+2)%3][0][1]-Y[(i+1)%3][0][1]*Y[(i+2)%3][0][0] for i in range(3)]
            assert any(W)
            def combs(B):return [sum(x*b[i]for x,b in zip(W,B))for i in range(len(B[0]))]
            L=combs([u[1]for u in Y])
            G=square_obst(one,o,cc*one,True)[-1](L)
            H=combs(E);d=determinant([j,H,G])
            if not d:
                assert j==[o,o,4*one] and G==[o,o,8*one] and H[0]
            print('B=0',cc,k,'delta',d,flush=True)
def endpoint():
    T=nmod_mpoly_ctx.get(('a','b'),13);a,b=T.gens();one=0*a+1
    F,j,E,K,L,last=quad_obst(a,b,-one,one,'affine')
    f=F//a
    assert f*a==F
    r=(a+b+1)**6*(a-b-1)**7
    assert not determinant(K)%r
    d=determinant(K)//r
    lm=quad_lambda(K)[0]
    V=[sum(q*m[i]for q,m in zip(lm,E))for i in range(3)]
    delta=quad_delta(j,V,L,last,lm)
    assert f.resultant(d,1).gcd(f.resultant(delta,1))==1
    assert d.subs({'a':0}).gcd(delta.subs({'a':0}))==1
    for s in (-1,1):assert F.compose(a,s*a-1)==4*a**5*(a*a-8*s*a+1)
    R=fmpq_mpoly_ctx.get(('r',));q,=R.gens()
    h=coeff([q],2,13)
    assert all(h[i].coeffs()[0].p%13==0 for i in range(8,13))
    assert int(h[8].coeffs()[0].p)%169 and int(h[13].coeffs()[0].p)%13
    print('quadratic with t=-1: two coprime elimination checks passed',flush=True)
if __name__=='__main__':
    square();deep_square();generic();endpoint()
