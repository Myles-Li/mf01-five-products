"""General b equations for the relative reduction, homogeneous coordinates."""
from columns168 import columns,det,prod,conv,root,nmod_mpoly_ctx
from itertools import combinations
from lastgate import forms
from fixed_b168_extra import augmented,even_secants
from pathlib import Path
import sys,os
dst=Path('tmp/nonpar')
ws=(1,2,3,4,5,6,7,13)
def generate():
    R=nmod_mpoly_ctx.get(tuple('abcdfhvu'),13)
    a,b,c,d,f,h,v,u=R.gens()
    H=[a**0,a,b,c,d,f,h];W=prod(H,H,6)+[v]
    P=W+[0*a]*5+[-u*x for x in W]+[0*a]*12
    F,L,j,e,Q=forms(P)
    g=-F.pop(19);beta=a/4
    B=root(root(P,16),8)
    q=[2*L[2]+(beta**2-B[2])*L[0],2*L[3]+2*beta*L[2]-B[3]*L[0]]
    bracket=lambda x,y:x[0]*y[1]-x[1]*y[0]
    X=bracket(j,e);Y=bracket(e,q);D=bracket(j,q)
    A=X*Q[2]+L[0]*(Y*j[2]-D*e[2])
    Z=L[0]*D**2-4*X*Y
    sub=lambda p:p.compose(a,b,c,d,f,h,v,u,0*a)
    *_,M,aa=columns(True)
    M=[tuple(map(sub,row))for row in M[:8]]
    J=[det([M[0],M[1],M[i],M[k]]) for i,k in combinations(range(2,8),2) if i+k<=9]
    return R,list(F.values())+[A,Z]+J+[even_secants(R,list(F.values()),b)],g

def write(poly,name):
    with (dst/name).open('w')as out:
        print(13,len(poly),file=out)
        for g in poly:
            weight=sum(x*y for x,y in zip(ws,g.monoms()[0]))
            print(weight,len(g),file=out)
            print(weight,len(g),flush=True)
            for m,r in g.terms():
                assert sum(x*y for x,y in zip(ws,m))==weight
                print(*m[2:],m[1],int(r),file=out)
if __name__=="__main__":
    if os.name=='nt':
        import ctypes
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    dst.mkdir(exist_ok=True)
    R,F,g=generate()
    write(F,"symbol.dat")
    write([g],"base.dat")
    T,A,(gg,*_)=augmented()
    a=T.gens()[0]
    regs=(a,a*a,*T.gens()[1:])
    assert all(t.compose(*regs)==s for t,s in zip(F+[g],A+[gg]))
    print('b=a^2 consistency',len(F))
