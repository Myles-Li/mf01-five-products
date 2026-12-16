"""Order (13,13), p2=0, Z denotes squared half-distance.
Use p1 (weight 1) as the first variable in the transfer algorithm.
"""
from lastgate import *
from module13 import det
from transfer_test import dump
def convert(f,k,w,T):
    data={}
    for m,c in f.to_dict().items():
        b=k-weight(m,w)
        assert b>=0 and b%2==0
        data[(b//2,)+m[1:]]=c if hasattr(c,'p')else int(c)
    return T.from_dict(data)
def source(p=0):
    R,w,P=inputs(13,13,(2,),p)
    T=(nmod_mpoly_ctx.get(('z','p3','p4','p5','p6','p7'),p) if p else
       fmpq_mpoly_ctx.get(('z','p3','p4','p5','p6','p7')))
    Q=[convert(f,i,w,T) for i,f in enumerate(P)]
    return T,(2,3,4,5,6,7),Q
def section(D=89,p=103,a=1):
    T,w,P=source()
    F=forms(P)[0]
    z,h,u,*_=T.gens()
    F[4]=u+a
    path=f'tmp/b13a{p}.txt'
    write(path,F,w,p)
    return run(path,w,D,1,'allrank')
def prepare(D=83,p=103):
    T,w,P=source()
    F=forms(P)[0]
    path=f'tmp/b13p{p}'
    write(path+'.txt',F,w,p)
    T,w,P=source(p)
    _,_,j,e,l=forms(P)
    delta=det(j,e,l)
    dump(T,w,[delta],p,D,path+'.seed',1)
    return path
