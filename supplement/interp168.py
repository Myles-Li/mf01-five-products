"""Interpolate exact coefficient identities over F13 from conjugate pairs."""
from pathlib import Path
import subprocess,sys,os
from flint import nmod_mat
base=Path('tmp/nonpar')
ws=(3,4,5,6,7,13)
def weight(x):return sum(w*((x>>k)&127)for k,w in zip(range(35,-1,-7),ws))
def pairs(q):
    a,b=q%13,q//13
    u,v=1,0
    re,im=[],[]
    for k in range(84):
        re.append(u);im.append(v)
        u,v=(u*a+2*v*b)%13,(v*a+u*b)%13
    return [re,im]
def coeff():
    A=nmod_mat([y for q in range(13,55) for y in pairs(q)],13)
    V=A.inv()
    assert V*A==V**0
    E=nmod_mat(pairs(2)+pairs(67),13)
    with (base/'weights.bin').open('wb')as f:
        for row in V.tolist()+(E*V).tolist():
            assert len(row)==84
            f.write(bytes(map(int,row)))
def meta(D=166):
    with (base/'plan2.txt').open()as f:
        d,m,n,k=map(int,next(f).split())
        C=[list(map(int,next(f).split()))for _ in range(n)]
        for i in range(k):next(f)
        keys=list(map(int,next(f).split()))
    assert d==166 and m==3026 and n==1995 and len(keys)==m and D==d
    cw=[weight(i)for i in keys]
    rw=[row[0]for row in C]+[104]+[104+j for j in ws]
    pc=[row[3]for row in C]
    deg=(sum(rw[:n])-sum(cw[i]for i in pc))//2
    assert sorted(cw)==cw and len(set(pc))==n and deg==56236
    with (base/'scalar.meta').open('w')as out:
        print(n,m,7,2,D,file=out)
        for row in (pc,cw,rw):print(*row,file=out)
    from bisect import bisect_right
    print(n,m,D,deg,'bytes',sum(bisect_right(cw,d-2*k)for d in rw for k in range(d//2+1)))
if __name__=='__main__':
    coeff()
    meta()
    if len(sys.argv)>1:
        subprocess.run([str(Path(sys.argv[1]).resolve())],cwd=base,check=True,
            creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
