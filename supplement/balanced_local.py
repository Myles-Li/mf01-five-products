"""Local coordinates with fixed p4 axis at the boundary of the p2=0 slice."""
from lastgate import inputs,forms
from flint import fmpq_mpoly_ctx,fmpq_mat,ctx
from local14 import weight,mons
from module13 import det
ctx.threads=1
def axis(typ,D,T=None):
    R,w,P=inputs(13,13,(2,))
    F,_,j,e,l=forms(P)
    # z is the squared endpoint radius. u,p3,p5,p6,p7 vary.
    T=fmpq_mpoly_ctx.get(('z','u','v','m','n','t'))
    z,u,v,m,n,t=T.gens()
    a,b=(10,50) if typ else (1,0)
    def h(f,d):
        dic={}
        for x,c in f.to_dict().items():
            rem=d-weight(x,w)
            assert rem%2==0 and rem>=0
            key=(rem//2,x[0],x[1],x[3],x[4],x[5])
            val=c*(a**x[2])
            dic[key]=dic.get(key,0)+val
        return T.from_dict(dic).compose(z,u,v,m,n+b,t)
    def tr(f):return T.from_dict({m:c for m,c in f.to_dict().items()if sum(m)<=D})
    H=[tr(h(f,d))for d,f in F.items()]
    V=[[tr(h(f,q+16*i)) for f,q in zip(col,(10,11,13))]for i,col in enumerate((j,e,l))]
    return H,V
def rank6(typ,D,mod=0,cl=1):
    H,V=axis(typ,D)
    T=H[0].context()
    def tr(f):return T.from_dict({m:c for m,c in f.to_dict().items()if sum(m)<=D})
    def mul(f,h):return tr(f*h)
    j,e,l=V
    h=sum((-1)**k*mul(j[k],mul(e[(k+1)%3],l[(k+2)%3])-mul(e[(k+2)%3],l[(k+1)%3]))*((-1)**k) for k in range(3))
    H.append(h)
    b=2 if typ else 4
    B=sorted(mons(D,(1,)*6),key=lambda m:(sum(m),m))
    G=(2,1,3,5,6,7)
    ix={v:i for i,v in enumerate(x for x in B if weight(x,G)%b==cl)}
    rows=[]
    for f,d in zip(H,[9,17,18,19,21,25,82]):
        if not f:continue
        vals=[(v,int(c.p)*pow(int(c.q),-1,mod)%mod if mod else c,sum(v)) for v,c in f.to_dict().items()]
        assert all((weight(v,G)-d)%b==0 for v,c,k in vals)
        lo=min(z for v,c,z in vals)
        for m in B:
            if sum(m)+lo>D:break
            if (weight(m,G)+d)%b==cl:rows.append((sum(m)+lo,m,vals))
    piv={}
    for _,m,terms in sorted(rows,key=lambda t:-t[0]):
        row={ix[tuple(x+y for x,y in zip(m,v))]:c for v,c,k in terms if sum(m)+k<=D and c}
        while row:
            i=min(row)
            if i not in piv:
                a=pow(row[i],-1,mod) if mod else 1/row[i]
                piv[i]={j:(a*c%mod if mod else a*c) for j,c in row.items()};break
            a=row[i]
            for j,c in piv[i].items():
                e=row.get(j,0)-a*c
                if mod:e%=mod
                if e:row[j]=e
                elif j in row:del row[j]
    kept=[m for m,i in ix.items()if i not in piv]
    print(typ,D,cl,len(rows),len(ix),len(piv),len(kept),kept,flush=True)
    return len(kept)
