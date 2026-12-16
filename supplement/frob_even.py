"""Odd differential of the five constraints near an even polynomial at p=13."""
from frob13 import *
from frob_square import determinant
from math import comb
def calc():
    T=nmod_mpoly_ctx.get(('a','b','c','s'),13);a,b,c,s=T.gens()
    o=0*a;one=o+1
    # M = x^6+a x^4+b x^2+c
    N=[one,o,a,o,b,o,c]
    base=N+[o]*19+[-m for m in N[:-1]]
    cols=[]
    for j in [3,5,19,7,13]:
        v=[o]*32
        if j==7:
            for k in range(13):v[7+2*k]=one*(-1)**k*comb(12,k)
        elif j==13:v[13:20]=N
        elif j==3:v[3]=one;v[5]=-one;v[29]=-one;v[31]=one
        elif j==5:v[5]=one;v[31]=-one
        else:v[j]=one
        L,_,J,E,Q=forms([x+s*y for x,y in zip(base,v)])
        H=L.pop(18).subs({'s':0})
        def d(f):return f.derivative(3).subs({'s':0})
        cols.append([d(f)for f in L.values()]+[d(f)for i in (1,2) for f in (J[i],E[i],Q[i])])
        J0=[f.subs({'s':0})for f in (J[0],E[0],Q[0])]
    M=[list(r)for r in zip(*cols)]
    return T,H,M[:5],M[5:],J0
if __name__=='__main__':
    T,H,M,_,_=calc()
    a,b,c,s=T.gens()
    print('H',H.factor())
    D=determinant(M)
    print('terms',len(D))
    h=H.compose(a,b,-1-a-b,s)
    d=D.compose(a,b,-1-a-b,s)
    print('h',h.factor(),'d terms',len(d))
    for g,_ in h.factor()[1]:
        if d%g:
            print('res',d.resultant(g,1).factor())
