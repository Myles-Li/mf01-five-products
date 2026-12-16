"""Simpler tests when -1 < nu(g) < 0 in the balanced case at infinity."""
from pathlib import Path
import os,sys,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('enable assertions')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from frob_square import quad_obst,product_poly,determinant as det,square_obst
from flint import nmod_poly,nmod_mpoly_ctx,nmod_mat,ctx
from verify_ordinary27_zero import root,conv
ctx.threads=1

def nonquad():
    T=nmod_mpoly_ctx.get(('b','t'),13)
    b,t=T.gens();I=b**0;O=b*0
    F,j,E,S,M,proj,last=quad_obst(I,b,t,O,'direct')
    chi=(b-t)**2+t
    def clean(h):
        while h:
            g=h.gcd(t*chi)
            if g.is_constant():break
            h=h//g
        return h
    def row(n):return [O]*n+[I]
    H1=[row(26),row(27),row(13),[O]*13+M,row(25)]
    cols=[proj(h) for h in H1]
    A=[list(r)for r in zip(*(x[0] for x in cols))]
    def cof(H):
        return [(-1)**i*det([r[:i]+r[i+1:]for r in H])for i in range(len(H)+1)]
    def q2(h,z):
        L=[sum(x*a for x,a in zip(r,h)) for r in zip(*(v[1] for v in z))]
        Q=last(L)
        return Q[1]-E[1]*Q[0]
    P,Q=clean(det(A)),clean(q2(cof(A[:4]),cols))
    assert F.resultant(P,0).gcd(F.resultant(Q,0))==t
    par=[j[i]-E[i]*j[0]for i in (1,2)]
    assert F.resultant(par[0],1).gcd(F.resultant(par[1],1))==(b+3)**4
    assert F.subs({'b':10}).gcd(par[0].subs({'b':10})).gcd(par[1].subs({'b':10}))==t**4
    H=b*b+2*b+7
    s=2*b+11;d=-1-s
    def pol(k):
        P=[I]
        for c,n in ((-s,16-k),(s,14),(-d,2)):
            for _ in range(n):P=product_poly(P,[c,I])
        return P
    C=[proj(h)for h in [H1[0],*H1[2:],pol(9),pol(10)]]
    def at(f):return f.compose(b,3*b+11)%H
    K=[list(map(at,r))for r in zip(*(x[0]for x in C))]
    V=list(map(at,cof(K)))
    assert V==[9*b+5,11,10*b+2,3*b+10,10*b+4,10*b+6]
    assert at(q2(V,C))==2*b+3 and H.gcd(2*b+3)==I
    print('non-even quadratic times square, gcd t and obstruction 2b+3')

def double():
    X=nmod_poly([0,1],13);C=X**2+1;B=C**7
    U=X**13*C;V=X**25
    assert (U%B)[11]==5 and (V%B)[11]==7
    Z=4*U-V
    assert Z%B==X**13+8*X**9+7*X**7+11*X**5+3*X**3+2*X
    g1=(4*X**14-7*X*C**6*(Z//B))%B
    g2=(8*X**14*C-X*B*(Z//B))%B
    assert [g1[12],g2[12],g1[10],g2[10]]==[6,12,3,0]
    G=X**7-3*X**5+6*X**3-10*X
    assert (G*G-B).degree()==6 and (G*G-B)[6]==9
    assert divmod((Z%B)-X**13,G)==(8*X**2+5,4*X**5+X**3)
    # b0 = 6. Check the projected resultant at G9/G10 = 5 directly.
    T=nmod_mpoly_ctx.get(('x',),13)
    I=T.gens()[0]**0;O=0*I
    F,j,Et,pr,_=square_obst(I,6*I,O,'direct')
    _,_,_,_,_,_,_,last=square_obst(I,6*I,O,True)
    cols=[[O]*k+[I]+[O]*(12-k)for k in (12,11,10,9)]
    z=[pr(s)for s in cols]
    K,L,V=[x[0]for x in z],[x[1]for x in z],Et[:]
    pr(product_poly([O,6*I,I,I],[O,6*I,I,I])+[O]*6)
    M=Et[-1]
    a=[p+5*q for p,q in zip(K[2],K[3])]
    r=det(K[:2]);assert r==2
    co=[det([K[1],a]),det([a,K[0]]),r,5*r]
    assert all(not sum(x*y for x,y in zip(w,co))for w in zip(*K))
    ll=[sum(x*y for x,y in zip(w,co))for w in zip(*L)]
    e=[sum(x*y for x,y in zip(w,co))for w in zip(*V)]
    Q=last(ll)
    def bracket(a,b):return det([a,b,M])
    assert bracket(j,Q)**2-4*bracket(j,e)*bracket(e,Q)==3*I
    print('inner even double, projected resultant 3, second-root coefficients OK')

def quartic():
    T=nmod_mpoly_ctx.get(('a','b','c','v'),13)
    a,b,c,v=T.gens()
    # c in the next three lines is the quadratic coefficient of the centered quartic.
    S=[a**0,a**0,2*a*v,(a**2+c/2)*v**2]+[a*0]*7
    B=root(S,8)
    assert (conv(B,B,9)-S[9])%(v**3)==6*c*v**2
    S=root([a**0,4*a,6*a*a,4*a**3+b,a**4+a*b+c,v],15)
    W={k:conv(S,S,k)for k in range(16,22)}
    U,rem=divmod(W[19]-10*b*W[16]+a*W[18],v)
    assert not rem
    def mons(d):
        for e in range(d//5+1):
            for l in range((d-5*e)//4+1):
                for j in range((d-5*e-4*l)//3+1):
                    yield (d-5*e-4*l-3*j,j,l,e)
    idx={t:i for i,t in enumerate(mons(75))}
    assert len(idx)==1501 and idx[0,0,0,15]==1500
    # Each row is exactly one monomial multiple of a polynomial.
    A=nmod_mat(3597,1501,13)
    k=0
    for h,P in [(14,U),(16,W[16]),(18,W[18]),(20,W[20]),(21,W[21])]:
        for m in mons(75-h):
            for ex,t in P.to_dict().items():A[k,idx[tuple(j+l for j,l in zip(ex,m))]]=int(t)
            k+=1
    assert k==3596 and A.rank()==1486
    A[k,1500]=1
    assert A.rank()==1486
    assert W[16].subs({'v':0})==a**13*b+11*b**4*c+8*c**4
    assert W[18].subs({'v':0})==12*b**2*(b**4+4*c**3)
    assert not W[17].subs({'v':0,'b':0,'c':0}) and not W[17](1,4,3,0)
    y=nmod_poly([0,1],13);N=(y*y+2)*(y+2)**2
    assert N==(y+1)**4+4*(y+1)+3
    S=(y*y+2)**7*(y+2)
    K=nmod_mat([[int((p%S)[i])for p in (y**26,y**13,y**13*N,y**25)]for i in (14,13,12,11)],13)
    assert int(K.det())==11
    print('quartic ordinary matrix det 11, direct Macaulay rank equality 1486')
if __name__=='__main__':
    nonquad()
    double()
    quartic()
