from lastgate import inputs,forms
from flint import fmpq_mpoly_ctx,fmpq_mat
from local14 import weight,mons
def chart(D):
    R,w,P=inputs(13,13,(1,))
    F,_,j,e,l=forms(P)
    T=fmpq_mpoly_ctx.get(('z','a','b','c','d','e'))
    W=(2,2,3,1,2,3)
    Q=[T.from_dict({((d-weight(v,w))//2,)+v[:2]+v[3:]:c for v,c in f.to_dict().items()}) for d,f in F.items()]
    def piece(f,d):
        return T.from_dict({((d-weight(v,w))//2,)+v[:2]+v[3:]:c for v,c in f.to_dict().items()
                            if (d-weight(v,w))//2+sum(v)-v[2]<=D})
    from module13 import det
    z,a,b,c,d,e7=T.gens()
    H=det(*[[piece(f,10+16*i+q) for f,q in zip(V,(0,1,3))] for i,V in enumerate((j,e,l))])
    Q.append(H)
    M=list(mons(D,(1,)*6))
    cols=[m for m in M if weight(m,W)%4==1]
    ix={v:i for i,v in enumerate(cols)}
    rows=[]
    for q,d in zip(Q,[*F,82]):
        val=[(v,c) for v,c in q.to_dict().items() if sum(v)<=D]
        for m in M:
            if (weight(m,W)+d)%4!=1:continue
            row=[0]*len(cols)
            for v,c in val:
                if sum(v)+sum(m)<=D:row[ix[tuple(x+y for x,y in zip(m,v))]]=c
            if any(row):rows.append(row)
    M=fmpq_mat(rows)
    print('quartic',D,len(cols),len(rows),M.rank(),len(cols)-M.rank())
    return len(cols)-M.rank()
if __name__=='__main__':
    for i in (2,3,4):chart(i)
