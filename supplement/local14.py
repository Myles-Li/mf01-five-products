"""Local rank experiment at 14/15, adjacent to collapsed endpoint x^16(x-1)^16.
Forms in q are from the derivative, with q0=1. Project x=0 and x=1.
"""
from layer_forms import forms
import flint as fl
from math import comb
from itertools import product

def finite(p):
    F=forms(14,15,p)
    R=F[9].context()
    a,b,c,d=R.gens()
    # P=x^16*(x-1)^16*(1+a/x+b/x^2+c/(x-1)) + d H ; H'=32 x^13 (x-1)^14
    # derivative divided by 32 x^13 (x-1)^14
    # 16*x^2*(x-1)^2 +16*x^3*(x-1)
    # a*(15*x*(x-1)^2 +16*x^2*(x-1))
    # b*(14*(x-1)^2+16*x*(x-1))
    # c*(16*x^2*(x-1)+15*x^3)
    y=[(-48+31*a+31*c)/32,(16-46*a+30*b-16*c)/32,(15*a-44*b)/32,d+14*b/32]
    return [f.compose(*y) for f in F.values()]

def weight(t,w):
    return sum(a*b for a,b in zip(t,w))

def mons(d,w):
    if len(w)==0:yield ()
    else:
        for a in range(0,d//w[0]+1):
            for s in mons(d-w[0]*a,w[1:]):yield (a,)+s

def rows(F,d,w):
    basis=sorted(mons(d,w),key=lambda t:weight(t,w))
    index={a:i for i,a in enumerate(basis)}
    for f in F:
        vals=[(i,c,weight(i,w)) for i,c in f.to_dict().items() if weight(i,w)<=d]
        if not vals:continue
        k=min(r for i,c,r in vals)
        for t in mons(d-k,w):
            s=d-weight(t,w)
            row=[0]*len(basis)
            for i,c,r in vals:
                if r<=s:row[index[tuple(x+y for x,y in zip(i,t))]]=c
            yield row

def local(F,d,w,p):
    A=list(rows(F,d,w))
    m=fl.nmod_mat(A,p) if p else fl.fmpq_mat(A)
    return len(A),m.ncols(),m.ncols()-m.rank()

if __name__=='__main__':
    p=1009
    F=finite(p)
    w=(1,2,1,9)
    for k in (12,14,16,17):print(k,local(F,k,w,p),flush=True)
