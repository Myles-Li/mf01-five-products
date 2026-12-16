"""Hyperplane p1=k*Z for general (12,14) endpoint orders."""
from lastgate import *
from module13 import det
from transfer_test import dump
from functools import lru_cache
@lru_cache(None)
def tilt(k,p=0):
    R,w,P=inputs(12,14,(),p)
    S=(nmod_mpoly_ctx.get(R.names()[1:],p) if p else fmpq_mpoly_ctx.get(R.names()[1:]))
    return S,w[1:],[h.compose(S.constant(k),*S.gens())for h in P]
def prepare(k=1,p=103):
    S,w,P=tilt(k)
    F=forms(P)[0]
    path=f'tmp/tilt12-{k}-{p}'
    write(path+'.in',F,w,p)
    R,w,Q=tilt(k,p)
    _,_,j,e,l=forms(Q)
    dump(R,w,[det(j,e,l)],p,83,path+'.seed',1)
    return path
def section(k=1,p=103,pair=False,D=87):
    S,w,P=tilt(k)
    R=fmpq_mpoly_ctx.get(('p2','p3','p5','p6','p7'))
    v=list(R.gens());v.insert(2,R.constant(-1))
    F={i:h.compose(*v)for i,h in forms(P)[0].items()}
    if pair:F[4]=v[0]**2+1
    path=f'tmp/tilt12-{k}-{p}-s{int(pair)}.txt'
    write(path,F,(2,3,5,6,7),p)
    return run(path,(2,3,5,6,7),D,1,'allrank')
def matrices(k=1,p=103):
    path=prepare(k,p)
    s=subprocess.check_output(['tmp/rect.exe',path+'.in','6','87','1','234567',path+'.seed',path+'.bin'],text=True)
    print(s[s.index('rules'):],flush=True)
    return path+'.bin'
def transfer(k=1,p=103):
    path=matrices(k,p)
    out=subprocess.check_output(['tmp/rcc.exe',path],text=True)
    print(out,flush=True)
    return out
