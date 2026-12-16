"""Five high equations and last-gate tests at every noneven quadratic collision."""
from frob_square import nmod_mpoly_ctx, quad_obst, quad_delta, determinant, product_poly
from math import comb
from fractions import Fraction
if not __debug__: raise RuntimeError("enable assertions")

def series():
    T=nmod_mpoly_ctx.get(('b','c'),13);b,c=T.gens()
    h=[b*0+1]
    for k in range(1,17):
        h.append(((b if k==1 else c if k==2 else 0)-sum(h[l]*h[k-l]for l in range(1,k)))/2)
    assert h[9]==8*b*(b*b+2*c)*(b*b-4*c)*c**2
    assert h[10]==9*(b*b+7*c)*(b*b-4*c)*c**3
    assert h[13].subs({'c':0})==6*b**13
    assert all(not f%(b*b-4*c) for f in h[2:])
    assert ((b*(b*b+2*c)).subs({'c':1})).gcd(b*b+7)==1
    z=Fraction(1)
    for k in range(1,14):
        z*=Fraction(3-2*k,2*k)
        if 8<=k<=12:assert z.numerator%13==0
        if k==8:assert z.numerator%169!=0
        if k==13:assert z.numerator%13!=0
    print("local coefficients checked")

def check():
    T=nmod_mpoly_ctx.get(('a',),13);x,=T.gens();o=x*0;I=o+1
    for a,b,t,p,Z,s in [(x,-I-x,-(x+1)**2,x*x+x+2,I,-1-x),
                        (I,x,3*x+11,x*x+2*x+7,o,2*x+11)]+[
                        (x,-u*x-1,-I,x*x+8*u*x+1,I,u*I)for u in (-1,1)]:
        assert len(p.factor()[1])==1 and p.factor()[1][0][1]==1
        assert not (s*s+t)%p and not (s*s+a*s+b)%p
        d=-a-s
        assert s%p and (s-d)%p and (s+d)%p
        F,j,E,S,M,proj,last=quad_obst(a,b,t,Z,'direct')
        assert not F%p
        def polar(root,k):
            P=product_poly(S,S)
            for _ in range(k):
                Q=[o]*(len(P)-1)
                for i in range(len(Q)-1,-1,-1):
                    Q[i]=(P[i+1]+(Q[i+1]*root if i+1<len(Q)else o))%p
                assert not (Q[0]*root+P[0])%p
                P=Q
            return P
        def test(K,H,fixed):
            A=[[f%p for f in row]for row in zip(*K)]
            if len(K)==5:
                z=determinant(A)%p
                assert z
                print('five columns',z)
                return
            assert len(A)==5 and len(K)==6
            v=[(-1)**k*determinant([r[:k]+r[k+1:]for r in A])%p for k in range(6)]
            L,B=zip(*H)
            E1=E if fixed else [sum(q*m[i]for q,m in zip(v,B))for i in range(3)]
            delta=quad_delta(j,E1,L,last,v)%p
            assert delta and any(v)
            print('six columns',v,'delta',delta)
        def cols(P,fixed=False):
            V=[proj(q)for q in P]
            test([u[0]for u in V],[u[1:]for u in V],fixed)
        print("p =",p,"root",s)
        R=[-Z**26]+[o]*25+[I];G=[o]*13+[I]
        if t!=-I:
            assert (t+Z*Z)%p
            W=[o if k%2 or not k else (comb(13,k//2)//13)*((-Z*Z)**(13-k//2)-t**(13-k//2))for k in range(25)]
            cols([R,G,[o]*13+M,product_poly(W,M),polar(s,9),polar(s,10)],True)
            if not Z:assert not ((2*x-2)*t+2*x*x)%p
            continue
        if s==-I:
            cols([R,G]+[polar(s,k)for k in (9,10,11,13)])
        else:
            for v in (s,-s):
                cols([R,G,polar(s,9),polar(s,10),polar(-s,8),polar(v,13)])
            cols([R,G,polar(s,9),polar(-s,8),[o]*13+M])
if __name__=="__main__":
    series()
    check()

