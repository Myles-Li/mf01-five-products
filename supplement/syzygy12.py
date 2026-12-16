"""Independent liftable syzygies at the special point, grouped by weight."""
from local12six import *
from itertools import combinations
from functools import lru_cache
from module13 import det
import subprocess
d=(5,9,9,10,11)
@lru_cache(None)
def group(k):
    return [m for m in mons(k,W) if weight(m,W)==k]
def setup():
    H=reduced(11)
    T=H[0].context()
    A,B,E,C,V=T.gens()
    B0=A*A/4-E
    C0=-A*E/2
    V0=E*E/4
    G=[T.from_dict({m:c for m,c in h.to_dict().items() if weight(m,W)==s}).compose(A,B+B0,E,C+C0,V+V0) for s,h in zip(d,H)]
    I=[]
    for i,j in combinations(range(5),2):
        I.append((d[i]+d[j],{i:G[j],j:-G[i]}))
    for S,vars in [((0,2,3,4),(2,3,4)),((1,2,3,4),(1,3,4))]:
        U=[]
        for i in S:
            h=G[i];r=[]
            for j in vars:
                part=T.from_dict({m:c for m,c in h.to_dict().items() if m[j]})
                r.append(part//T.gens()[j])
                h-=part
            assert not h
            U.append(r)
        I.append((sum(d[i] for i in S)-sum(W[j] for j in vars),
            {i:(-1)**a*det(*(U[:a]+U[a+1:])) for a,i in enumerate(S)}))
    for k,sy in I:
        assert not sum(G[i]*h for i,h in sy.items())
        assert all(weight(m,W)+d[i]==k for i,h in sy.items() for m in h.monoms())
    return G,I
def rank(rel,cols,p=103,name='s12'):
    ix={v:i for i,v in enumerate(cols)}
    path='tmp/'+name+'.txt'
    with open(path,'w') as h:
        print(p,len(cols),sum(len(B)for B,A in rel),file=h)
        for B,A in rel:
            terms=[(i,m,int(c.p)*pow(int(c.q),-1,p)%p)for i,f in A.items()for m,c in f.to_dict().items()]
            for t in B:
                row=[(ix[i,tuple(a+b for a,b in zip(m,t))],c)for i,m,c in terms]
                print(len(row),' '.join('%d %d'%q for q in row),file=h)
    s=subprocess.check_output(['tmp/localtrial.exe',path],text=True).splitlines()
    return int(s[0].split()[1])
def per(k,I):
    cols=[(i,m) for i in range(5) for m in group(k-d[i])]
    r=rank([(group(k-j),A)for j,A in I if j<=k],cols)
    return len(group(k))-len(cols)+r
if __name__=='__main__':
    G,I=setup()
    H=0
    for k in range(37):
        v=per(k,I) if k>=14 else len(group(k))-sum(len(group(k-j)) for j in d)
        H+=v
        print(k,v,H,flush=True)
