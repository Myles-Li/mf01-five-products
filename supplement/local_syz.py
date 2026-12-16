"""Bilinear and three-odd syzygies among local rows, truncated by weight."""
from local_reduced import *
from itertools import combinations
from flint import nmod_mpoly_ctx
import subprocess
def odd(v):return weight(v,parity)%2
eps=(1,0,1,1,1)
d=(5,9,9,10,11)
def syzygies(D,p=103):
    F=reduce_system(D-min(d))
    assert tuple(map(low,F))==d
    T=nmod_mpoly_ctx.get(('a','b','e','c','f'),p)
    A,B,e,C,f=T.gens()
    def fm(t):return int(t.p)*pow(int(t.q),-1,p)%p
    G=[T.from_dict({m:fm(c) for m,c in h.to_dict().items()}) for h in F]
    U=[T.from_dict({m:int(c) for m,c in h.to_dict().items() if m[2]}) for h in G]
    V=[h-u for h,u in zip(G,U)]
    for i in (0,2,3,4):
        U[i]=U[i]//e
        V[i]=V[i]//f
        assert G[i]==U[i]*e+V[i]*f
    for i,j in combinations(range(5),2):
        yield d[i]+d[j],(eps[i]+eps[j])%2,{i:G[j],j:-G[i]}
    def minor(i,j,cap):
        def tr(h,k):
            return T.from_dict({m:int(c) for m,c in h.to_dict().items() if weight(m,W)<=k})
        return tr(tr(U[i],cap-d[j]+3)*tr(V[j],cap-d[i]+2)-tr(U[j],cap-d[i]+3)*tr(V[i],cap-d[j]+2),cap)
    for i,j,k in combinations((0,2,3,4),3):
        yield d[i]+d[j]+d[k]-5,1,{i:minor(j,k,D-d[i]),j:minor(k,i,D-d[j]),k:minor(i,j,D-d[k])}

def syz_matrix(D,p=103,extra=()):
    B=sorted(mons(D,W),key=lambda m:-weight(m,W))
    src=[m for m in B if odd(m)]
    dst=sorted([(i,m) for i in range(5) for m in B if odd(m)!=eps[i] and weight(m,W)<=D-d[i]], key=lambda im:-weight(im[1],W)-d[im[0]])
    ix={v:i for i,v in enumerate(dst)}
    rows=[]
    for k,o,A in syzygies(D,p):
        terms=[(i,m,int(c),weight(m,W)+d[i])for i,h in A.items() for m,c in h.to_dict().items() if weight(m,W)+d[i]<=D]
        for t in B:
            z=weight(t,W)
            if k+z>D or odd(t)==o:continue
            row=[(ix[i,tuple(u+v for u,v in zip(m,t))],c) for i,m,c,l in terms if z+l<=D]
            if row:rows.append(row)
    for h in extra:
        rows.append([(ix[i,m],c) for (i,m),c in h.items() if c])
    path='tmp/local-syzygies.txt'
    with open(path,'w') as out:
        print(p,len(dst),len(rows),file=out)
        for row in rows:print(len(row),' '.join('%d %d'%q for q in row),file=out)
    s=subprocess.check_output(['tmp/localtrial.exe',path],text=True).splitlines()
    print(D,len(src),len(dst),len(rows),s[0],len(src)-len(dst)+int(s[0].split()[1]),flush=True)
    return [dst[int(i)]for i in s[1].split()]
if __name__=='__main__':syz_matrix(28)
