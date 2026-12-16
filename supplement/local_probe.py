import projection as m, flint as F
from math import comb
p=1000003
def base(a):
    b=30-a
    A=a+(-a)%4
    B=32-A
    t0= -F.fmpq(A,32)-(B-b)
    u0= F.fmpq(A,32)*(B-b)+comb(B-b,2)
    return t0,u0

def mod(z):return int(z.p)*pow(int(z.q),-1,p)%p

def length(fs,d,exact=False):
    inds=[(i,j) for w in range(d) for i in range(w+1) for j in [w-i]]
    indexing={s:i for i,s in enumerate(inds)}
    rows=[]
    for f in fs:
        cells=[(j,k,v) for (_,j,k),v in f.to_dict().items() if j+k<d]
        for i,j in inds:
            row=[0]*len(inds)
            for r,s,c in cells:
                if r+s+i+j<d:
                    row[indexing[r+i,s+j]]=c
            if any(row): rows.append(row)
    if not rows:return len(inds)
    M=F.fmpq_mat(rows) if exact else F.nmod_mat(rows,p)
    return len(inds)-M.rank()

def test(a):
    t0,u0=base(a)
    f,*rest=m.build(a,30-a,p)
    v,u,t=f.context().gens()
    G=[f.resultant(y,0) for y in rest[:3]]
    Z=[g.compose(v,u+mod(u0),t+mod(t0)) for g in G]
    def order(z):
        return min(k for _,j,k in z.compose(v,u,t+mod(t0)).to_dict())
    print(a,t0,u0,[(g.degrees(),min([j for _,j,k in g.to_dict() if k==0],default=-1)) for g in Z],flush=True)
    for i,j in [(0,1),(1,2)]:
        L=order(G[i].resultant(G[j],1))
        seq=[]
        for d in (6,9,12,15,18,21,24,30,36):
            ell=length([Z[i],Z[j]],d)
            seq.append((d,ell))
            if ell>=L:break
        print(L,seq,flush=True)
if __name__=="__main__":
    for a in [15,14,12,11,10,8]:test(a)
