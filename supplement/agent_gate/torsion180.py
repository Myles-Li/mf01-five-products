"""Weight-18 torsion class on the k=1 ordinary chart."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,prod,nmod_mpoly_ctx,write13,wt
from ordinary27_actions import mons
from flint import nmod_mat
if not __debug__:raise RuntimeError("enable assertions")

def mon(xs,m):
    h=xs[0]**0
    for x,p in zip(xs,m,strict=True):h*=x**p
    return h

def t10():
    T=nmod_mpoly_ctx.get(('A','B','C','u'),13)
    a,b,c,u=T.gens()
    D=[a**0,a,b,c]
    W=prod(prod(D,D,6),[a**0,u],7)[1:]
    U=nmod_mpoly_ctx.get(tuple('abcdefg'),13)
    X=U.gens()
    for k in range(1,11):
        M=mons((1,2,3,4,5,6,7),k)
        N=mons((1,2,3,1),k)
        idx={m:j for j,m in enumerate(N)}
        rows=[]
        for m in M:
            f=mon(W,m)
            row=[0]*len(N)
            for j,t in f.to_dict().items():row[idx[j]]=int(t)
            rows.append(row)
        ker,count=nmod_mat(rows,13).transpose().nullspace()
        assert count==int(k==10)
    assert len(M)==38 and len(N)==67
    q=sum((mon(X,m)*int(ker[j,0])for j,m in enumerate(M)),X[0]*0)
    assert q
    q=q/q.to_dict()[(5,0,0,0,1,0,0)]
    assert not evaluate(q,W)
    return q

def evaluate(q,W):
    return sum((mon(W,h)*int(t)for h,t in q.to_dict().items()),0*W[0])

def torsion():
    T,F,L,J,E,Q,P=data_gen(1)
    z,a,b,c,d,e,g=T.gens()
    W=P[:8]
    assert W[7]==z**2*e
    q=t10()
    p=evaluate(q,W[1:])
    u=z*W[7]*p
    assert len(p)==62 and int(p(1,7,5,2,1,6,2))==2
    assert all(sum(x*y for x,y in zip(m,wt,strict=True))==18 for m in u.monoms())
    return T,F,p,u

def check(run=False):
    T,F,p,u=torsion()
    path=here/'k1t10.txt'
    log=here/'k1t10.log'
    old=path.read_bytes() if path.exists() else None
    write13(str(path),list(F.values())+[p],wt)
    assert old is None or old==path.read_bytes()
    if run:
        out=subprocess.check_output([str(here.parent/'tmp'/'down13.exe'),str(path),'6','43','1','123456','7','eg:0605600'],text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        log.write_text(out,encoding='ascii')
    lines=log.read_text(encoding='ascii').splitlines()
    assert [int(x.split()[3]) for x in lines if x.startswith('pass ')]==[32,268,3014]
    assert lines[-1]=='zero monomial exponents z,e,g 0 0 1'
    print('T10 source rank 37/38, six high equations plus T10 force g=0')
    print('weight-18 class, terms',len(u))
if __name__=='__main__':check(sys.argv[1:]==['run'])
