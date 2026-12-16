"""Filtered standard basis in a finite local truncation.
Process by increasing weighted degree. An overlap with least common multiple m
is needed only for a spanning tree on the components left by smaller overlaps.
"""
from local14 import mons,weight
from flint import fmpq
from time import perf_counter
from collections import defaultdict
def layer_basis(F,w,D,order,p=0,parity=None,trace=False,timeout=90):
    t0=perf_counter()
    def cf(x):return int(x.p)*pow(int(x.q),-1,p)%p if p else x
    n=len(w)
    assert 1<=D<64 and sorted(order)==list(range(n))
    # top digit stores the weight. The remaining exponents are positive.
    # Among equal weights highest lexicographic exponents come first.
    def key(v):return (weight(v,w)<<(7*n))+sum(v[i]<<(7*(n-j-1)) for j,i in enumerate(order))
    def deg(i):return i>>(7*n)
    def lcm(a,b):
        return key(tuple(max(i,j) for i,j in zip(exps[a],exps[b])))
    exps={key(v):v for v in mons(D,w)}
    groups=[[] for _ in range(D+1)]
    for k in exps:groups[deg(k)].append(k)
    groups=[sorted(g,reverse=True) for g in groups]
    relations=[[] for _ in groups]
    pairs=[defaultdict(list) for _ in groups]
    M=[];T=[];pivot={};cnt=0;npair=0
    def split(row):
        out=defaultdict(dict)
        for i,c in row.items():
            if c:out[deg(i)][i]=c
        return out
    def add(dst,b,src,shift):
        s=deg(shift)
        for d,terms in src.items():
            if d+s>D:continue
            y=dst[d+s]
            if p:
                for i,c in terms.items():
                    v=(y.get(i+shift,0)+b*c)%p
                    if v:y[i+shift]=v
                    else:y.pop(i+shift,None)
            else:
                for i,c in terms.items():
                    v=y.get(i+shift,0)+b*c
                    if v:y[i+shift]=v
                    else:y.pop(i+shift,None)
    for f in F:
        r=split({key(v):cf(c) for v,c in f.to_dict().items() if weight(v,w)<=D})
        if r:relations[min(r)].append(r)
    def newpivot(i,row):
        b=pow(row[deg(i)][i],-1,p) if p else 1/row[deg(i)][i]
        for x in row.values():
            for k,c in x.items():x[k]=c*b%p if p else c*b
        j=len(M)
        M.append(i);T.append(row)
        for k,m in enumerate(M[:-1]):
            h=lcm(i,m)
            if deg(h)<=D:pairs[deg(h)][h].append((j,k))
        for d in range(D-deg(i)+1):
            for a in groups[d]:pivot.setdefault(i+a,j)
    def process(d,row):
        nonlocal cnt
        y=row[d]
        while y:
            m=max(y)
            if m not in pivot:
                newpivot(m,row)
                return
            j=pivot[m]
            add(row,-y[m],T[j],m-M[j])
            cnt+=1
            if cnt%2000==0 and perf_counter()-t0>timeout:raise TimeoutError()
        del row[d]
        if d<D and row:relations[d+1].append(row)
    for d in range(D+1):
        for r in relations[d]:process(d,r)
        relations[d]=[]
        for m,P in pairs[d].items():
            verts=set(i for e in P for i in e)
            # Include all divisors of m with a leading relation.
            vertices=[j for j,x in enumerate(M) if j in verts or lcm(x,m)==m]
            labels={j:j for j in vertices}
            for k,i in enumerate(vertices):
                for j in vertices[:k]:
                    if labels[i]==labels[j]:continue
                    if lcm(M[i],M[j])!=m or M[i]+M[j]==m:
                        a,b=labels[i],labels[j]
                        labels={x:(b if y==a else y) for x,y in labels.items()}
            reps=sorted(set(labels.values()))
            for j in reps[1:]:
                i=reps[0]
                X=defaultdict(dict)
                add(X,1,T[i],m-M[i])
                add(X,-1,T[j],m-M[j])
                process(d,X)
                npair+=1
        dims=sum(k not in pivot and (parity is None or weight(exps[k],parity)%2) for k in groups[d])
        if trace and d>=9:print('d',d,'new',dims,'pivots',len(M),'pairs',npair,'adds',cnt,'s',round(perf_counter()-t0,2),flush=True)
        if perf_counter()-t0>timeout:raise TimeoutError()
    hist=[sum(k not in pivot and (parity is None or weight(exps[k],parity)%2) for k in g) for g in groups]
    return sum(hist),hist
def finite13(D,p=0,trace=False,timeout=90):
    from sixlocal import data
    fs=list(data().values())
    return layer_basis(fs,(1,2,2,3,3,9),D,(5,4,3,2,1,0),p,(0,0,1,0,1,1),trace,timeout)
if __name__=='__main__':print(finite13(29,1009,True,40))
