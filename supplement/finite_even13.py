"""Finite even directions of the 182 problem."""
from math import comb
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx
from frob_square import determinant,product_poly,conv
from lastgate import forms
from itertools import combinations
from functools import lru_cache

def series_P(U,V,D,E,F,g):
    o=0*U;one=o+1
    P=[o]*32
    for i,Y in enumerate((one,U,V,-F-g/2)):
        for j in range(17-i):
            if not (i+j):continue # constant
            if j:P[32-2*j]+=Y*comb(16-i,j)*(-1)**(16-i-j)
    for i,Y in enumerate((D,E,F)):
        for j in range(16-i):
            P[31-2*j]+=Y*comb(15-i,j)*(-1)**(15-i-j)
    for j in range(13):
        P[31-2*j]+=g*13*(-1)**(12-j)*comb(12,j)/(2*j+1)
    return P
def at_U0(extra=False):
    T=fmpq_mpoly_ctx.get(('v','h'));v,h=T.gens()
    o=h*0;I=o+1
    def at(P,k):
        F,L,j,e,q=forms(P)
        T1=[f for i,f in F.items() if i!=18]
        if extra:T1.extend(z[i]for i in (1,2) for z in (j,e,q))
        return [T.from_dict({(t[0],0):c for t,c in y.to_dict().items() if t[1]==k})for y in T1]
    cols=[]
    for j in range(3):
        A=[o,o,o];A[j]=h
        cols.append(at(series_P(o,v,o,*A),1))
    P=series_P(-32*h+64*h**2,v,32*h,-128*h*h,28*v*h,o)
    assert all(not x for x in at(P,1)+at(P,2))
    assert not forms(P)[0][18]%(h**3)
    assert forms(series_P(h,v,o,o,o,o))[0][18].derivative(1).subs({'h':0})==-8960*v**4/32768
    cols.append(at(P,3))
    # x^13*(Y^3+vY)
    A=product_poly(product_poly([-I,o,I],[-I,o,I]),[-I,o,I])
    for i,x in enumerate([-v,o,v]):A[i]+=x
    W=series_P(o,v,o,o,o,o)
    for i,x in enumerate(A):W[19-i]+=x*h
    cols.append(at(W,1))
    d=determinant([list(row)for row in zip(*cols)][:5])
    T0=nmod_mpoly_ctx.get(('v',),13)
    def strip(f):
        return T0.from_dict({(m[0],):int(c.p)*pow(int(c.q),-1,13)%13 for m,c in f.to_dict().items()})
    if extra:return strip(d/13),[list(row)for row in zip(*cols)],lambda x:strip(x/13)
    return strip(d/13),[[strip(x) for x in col]for col in cols]
if __name__=='__main__':
    d,M=at_U0();print(d.factor())

def at_V0():
    from frob_square import quad_obst
    T=nmod_mpoly_ctx.get(('t','r'),13);t,r=T.gens();I=0*t+1
    def part(f):return f.derivative(1).subs({'r':0})
    da=part(quad_obst(r,-I,t,I)[0])
    dr=part(quad_obst(0*t,-I,t,I,shift=r)[0])
    F,j,E,K,L,last=quad_obst(-dr*r,-I,t,I,shift=da*r)
    def z(f):return f.subs({'r':0})
    assert not part(F)
    N=z(K[1][0]);B=z(K[1][4])
    V=[[z(row[i])for i in (1,2,3)]+[part(N*row[4]-B*row[0])]for k,row in enumerate(K)if k!=1]
    return da,dr,N,B,determinant(V)

def v0_motion(allb=False):
    from frob_square import quad_obst
    T=nmod_mpoly_ctx.get(('t','b'),13);t,b=T.gens();o=t*0;one=o+1
    F,j,E,S,M,proj,last=quad_obst(o,b,t,one,'direct')
    def column(W):
        v=proj(product_poly(W,M))[0]
        return [v[i]for i in (0,3,4)]
    C=proj([o]*27+[one])[0]
    def residual(v):return [v[i]*C[0]-v[0]*C[k] for i,k in ((1,3),(2,4))]
    def step(i):
        W=[o]*27
        for j in range(1,14):
            if 2*j>=i:
                W[2*j-i]=one*(comb(13,j)*comb(2*j,i)*(-1)**(13-j+i)//13)
        return residual(column(W))
    def at(f):return f.subs({'b':-1})
    h=step(1);g=step(3)
    assert all(not f%((b+1)**2) for f in h)
    if allb:return [[f//((b+1)**2)for f in h],g,residual(column([o]*13+[-2*one]))]
    return [[at(f//((b+1)**2))for f in h],list(map(at,g)),list(map(at,residual(column([o]*13+[-2*one]))))]


