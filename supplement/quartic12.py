"""The fourth-root-of-unity chart at x^32+x^28."""
from lastgate import inputs,forms
from local14 import weight,mons
from flint import fmpq_mpoly_ctx
from module13 import det
def pieces(D,W,inc=True,tilt=0):
    R,w,P=inputs(12,14,(1,))
    if tilt:
        from flint import fmpq
        from math import comb
        h=fmpq(tilt,32)
        cf=[sum(comb(11,k-j)*comb(13,j)*(1-h)**(k-j)*(-1-h)**j for j in range(k+1)) for k in range(32)]
        Q=[P[0]]
        for k in range(1,32):
            u=sum(cf[k-i]*Q[i]for i in range(min(8,k)))
            if k<=7:Q.append(P[k]*(32-k)/32-u)
            else:P[k]=u*32/(32-k)
    F,_,j,e,l=forms(P)
    T=fmpq_mpoly_ctx.get(('z','a','b','c','d','e'))
    def piece(h,d):
        return T.from_dict({t:c for m,c in h.to_dict().items()
                 for t in [(d-weight(m,w),)+m[:2]+m[3:]] if weight(t,W)<=D})
    A=[(piece(h,d),d) for d,h in F.items()]
    if inc:
        H=det(*[[piece(f,10+16*i+q) for f,q in zip(V,(0,1,3))] for i,V in enumerate((j,e,l))])
        A.append((H,82))
    return A
def quartic(D,W=(1,2,3,5,2,3),r=3,p=0,tilt=0):
    G=(1,2,3,1,2,3)
    B=sorted(mons(D,W),key=lambda m:(weight(m,W),m))
    M=[m for m in B if weight(m,G)%4==r]
    ix={m:i for i,m in enumerate(M)}
    A=pieces(D,W,tilt=tilt)
    rows=[]
    for h,d in A:
        vals=[(m,c if not p else int(c.p)*pow(int(c.q),-1,p)%p,weight(m,W)) for m,c in h.to_dict().items() if weight(m,W)<=D]
        if not vals:continue
        k=min(v[2]for v in vals)
        for t in B:
            b=weight(t,W)
            if b+k>D:break
            if (weight(t,G)+d)%4==r:rows.append((k+b,t,b,vals))
    rows.sort(key=lambda r:-r[0])
    piv={}
    for _,t,b,v in rows:
        row={ix[tuple(i+j for i,j in zip(t,m))]:c for m,c,z in v if z+b<=D and c}
        while row:
            i=min(row)
            if i not in piv:
                a=pow(row[i],-1,p) if p else 1/row[i]
                piv[i]={j:(a*c%p if p else a*c) for j,c in row.items()}
                break
            a=row[i]
            for j,c in piv[i].items():
                e=row.get(j,0)-a*c
                if p:e%=p
                if e:row[j]=e
                elif j in row:del row[j]
    kept=[m for i,m in enumerate(M) if i not in piv]
    print(D,len(rows),len(M),len(piv),len(kept),kept[:24],flush=True)
    return kept
if __name__=='__main__':quartic(11)

