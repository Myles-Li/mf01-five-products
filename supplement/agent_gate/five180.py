"""Projection to z,a,b,D=H4,g. At most five completions for k=1."""
from pathlib import Path
import sys,subprocess
from itertools import combinations
from functools import lru_cache
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,root,write13,nmod_mpoly_ctx
from flint import nmod_mat
if not __debug__:raise RuntimeError("enable assertions")
basis=[(0,4),(2,2),(0,3),(1,2),(2,1),(0,2),(1,1),(2,0),(0,1),(1,0),(0,0)]

def presentation():
    T,F,L,J,E,q,P=data_gen(1)
    H=root(P,16)
    z,a,b,c,d,e,g=T.gens()
    d0=d+(d-H[4])/7
    def sub(f):return f.compose(z,a,b,c,d0,e,g)
    assert sub(H[4])==d
    f9,A,B,C,M,V=[sub(F[i])for i in [9,17,18,19,21,25]]
    def top(f):
        m=max(3*h[3]+5*h[5]for h in f.monoms())
        return T.from_dict({h:v for h,v in f.to_dict().items()if 3*h[3]+5*h[5]==m})
    def ce(f,i,j):
        return T.from_dict({m[:3]+(0,m[4],0,m[6]):u for m,u in f.to_dict().items()if (m[3],m[5])==(i,j)})
    rows=[(3,0,f9/7)]
    def red(f):
        out=0*z
        while f:
            topf=top(f)
            f-=topf
            for m,u in topf.to_dict().items():
                i,j=m[3],m[5]
                for v,w,p in rows:
                    if i>=v and j>=w:
                        t=T.from_dict({m[:3]+(i-v,m[4],j-w,m[6]):u})
                        f-=t*(p-c**v*e**w)
                        break
                else:out+=T.from_dict({m:u})
        return out
    assert top(f9)==7*c**3
    rows.append((1,3,red(B)/6))
    assert top(rows[-1][2])==c*e**3
    rows.append((0,5,red(V)/12))
    assert top(rows[-1][2])==e**5
    def vec(f):
        h=red(f)
        v=[ce(h,i,j)for i,j in basis]
        assert sum((c**i*e**j*x for x,(i,j)in zip(v,basis,strict=True)))==h
        return v
    R=[(17,A),(19,C),(20,c*A),(21,M),(22,e*A),(22,c*C),(23,c**2*A),(24,c*M),(24,e*C)]
    return [(w,vec(f))for w,f in R]

def equations():
    Q=presentation()
    # The point is used only to identify a one-dimensional layer.
    pt=(1,8,10,0,2,0,0)
    assert nmod_mat([[int(x(*pt))for x in r]for w,r in Q],13).rank()==5
    @lru_cache(None)
    def det(ri,ci):
        if len(ri)==1:return Q[ri[0]][1][ci[0]]
        return sum(((-1)**j*Q[ri[0]][1][v]*det(ri[1:],ci[:j]+ci[j+1:])for j,v in enumerate(ci)))
    cols=[3*i+5*j for i,j in basis]
    S=nmod_mpoly_ctx.get(('z','a','b','D','g'),13)
    raw=[]
    for ri in combinations(range(9),6):
        wt=sum(Q[i][0]for i in ri)
        for ci in combinations(range(7),6):
            deg=wt-sum(cols[i]for i in ci)
            if deg>41:continue
            f=det(ri,ci)
            if not f:continue
            assert all(sum(m[i]*w for i,w in enumerate((1,1,2,3,4,5,6)))==deg and not m[3] and not m[5] for m in f.monoms())
            src=(0,1,2,4,6)
            h=S.from_dict({tuple(m[i]for i in src):v for m,v in f.to_dict().items()})
            assert not h(1,8,10,2,0)
            raw.append(h)
    det.cache_clear()
    assert len(raw)==51 and sum(map(len,raw))==192792
    return raw

def check(run=False):
    path=here/'prk.txt'
    log=here/'prk.log'
    exp=path.read_bytes() if path.exists() else None
    write13(str(path),equations(),(1,1,2,4,6))
    assert exp is None or exp==path.read_bytes()
    if run:
        cmd=[str(here.parent/'tmp'/'shift13.exe'),str(path),'4','52','1','1246','3']
        out=subprocess.check_output(cmd,text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        log.write_text(out,encoding='ascii')
    lines=log.read_text(encoding='ascii').splitlines()
    assert lines[-1]=='weight 52 columns 10440 codimension at most 1'
    assert 'pass 0 new 1918 terms 1700378 first 1' in lines
    assert any(s.startswith('28 dim_bound 1 ')for s in lines)
    print(lines[-1])

if __name__=='__main__':check(sys.argv[1:]==['run'])
