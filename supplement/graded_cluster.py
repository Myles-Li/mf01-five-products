"""Quotient by the six homogeneous relations first, then multiply by f9.
Keep only quotient representatives as sources of further relations.
"""
from cluster12end import finite
from local14 import mons,weight
from flint import fmpq
from time import perf_counter
W=(1,2,3,4,2)
def graded(D,p=0):
    start=perf_counter()
    fs=finite()
    def coef(c):return int(c.p)*pow(int(c.q),-1,p)%p if p else c
    def inv(c):return pow(c,-1,p) if p else 1/c
    def add(row,b,y):
        for i,v in y.items():
            a=row.get(i,0)+b*v
            if p:a%=p
            if a:row[i]=a
            elif i in row:del row[i]
    def impose(row,piv):
        while row:
            i=min(row)
            if i not in piv:
                a=inv(row[i])
                piv[i]={k:(a*v%p if p else a*v) for k,v in row.items()}
                return
            add(row,-row[i],piv[i])
    groups=[[] for _ in range(D+1)]
    for m in mons(D,W):groups[weight(m,W)].append(m)
    # v,r,u,t,s priority
    for g in groups:g.sort(key=lambda m:(m[4],m[3],m[2],m[1],m[0]),reverse=True)
    index={m:j for j,m in enumerate(m for g in groups for m in g)}
    shifts=[[(m,coef(c),weight(m,W)) for m,c in f.to_dict().items()] for f in fs]
    def plus(m,t):
        return index[(m[0]+t[0],m[1]+t[1],m[2]+t[2],m[3]+t[3],m[4]+t[4])]
    reps={};kept=[];dims=[];nrows=0
    for d in range(D+1):
        piv={}
        for vals in reversed(shifts[:-1]):
            k=vals[0][-1]
            if k>d:continue
            assert all(j==k for _,_,j in vals)
            for t in groups[d-k]:
                nrows+=1
                impose({plus(m,t):v for m,v,_ in vals if v},piv)
        for i,row in sorted(piv.items(),reverse=True):
            r={}
            for j,v in row.items():
                if i==j:continue
                if j in reps:add(r,-v,reps[j])
                else:r[j]=r.get(j,0)-v
            if p:r={k:v%p for k,v in r.items() if v%p}
            reps[i]=r
        kept.append([m for m in groups[d] if index[m] not in piv])
        dims.append(len(kept[d]))
    print('homogeneous',nrows,len(index),len(reps),sum(dims),dims,'seconds',round(perf_counter()-start,2),flush=True)
    piv={}
    for d in range(D-5,-1,-1):
        for t in kept[d]:
            r={}
            for m,v,k in shifts[-1]:
                if k+d>D:continue
                j=plus(t,m)
                if j in reps:add(r,v,reps[j])
                else:r[j]=r.get(j,0)+v
            if not p:r={k:v for k,v in r.items() if v}
            else:r={k:v%p for k,v in r.items() if v%p}
            impose(r,piv)
    L=[sum(index[m] not in piv for m in g) for g in kept]
    print('multiplication',sum(dims[:D-4]),len(piv),sum(L),L,'seconds',round(perf_counter()-start,2),flush=True)
    return L
if __name__=='__main__':graded(26,1009)
