"""Local product, square-root exactness from a length-three recurrence."""
from flint import fmpq_mpoly_ctx,fmpq_mat,fmpq,ctx
from math import comb
from local14 import weight,mons
ctx.threads=1
def coeff(f,d,n):
    y=[f[0].context().constant(1)]
    for j in range(1,n+1):
        y.append(sum((i*(d+1)-d*j)*f[i-1]*y[j-i] for i in range(1,min(j,len(f))+1))/(d*j))
    return y
def eqs(A=12):
    R=fmpq_mpoly_ctx.get(('u','v','w','t'))
    u,v,w,t=R.gens()
    j=A//2
    l=(32-A)//2
    L=[u,v,w]
    h=coeff(L,2,j+3)
    U,V=coeff(L,4,9),coeff([t],4,9)
    def choose(a,k):
        return comb(a,k) if a>=0 and k<=a else ((-1)**k*comb(k-1-a,k) if a<0 else 0)
    F=sum(U[i]*V[k]*(-1)**(9-i-k)*choose(l//2-k,9-i-k) for i in range(10) for k in range(10-i))
    return h[-3:]+[t**(l+1),F]
def sparse_local(fs,D,weights=(1,2,3,1),p=0):
    B=sorted(mons(D,weights),key=lambda v:(weight(v,weights),v))
    ix={t:i for i,t in enumerate(B)}
    pivots={}
    data=[]
    for h in fs:
        vals=[(v,c if not p else int(c.p)*pow(int(c.q),-1,p)%p,weight(v,weights)) for v,c in h.to_dict().items()]
        low=min(v[2] for v in vals)
        for t in mons(D-low,weights):
            w=weight(t,weights)
            data.append((w+low,t,vals,w))
    data.sort(key=lambda a:a[0],reverse=True)
    for k,t,vals,w in data:
        row={ix[tuple(x+y for x,y in zip(t,v))]:c for v,c,j in vals if c and j+w<=D}
        while row:
            i=min(row)
            if i not in pivots:
                a=pow(row[i],-1,p) if p else 1/row[i]
                pivots[i]={j:(a*c%p if p else a*c) for j,c in row.items()}
                break
            a=row[i]
            for j,c in pivots[i].items():
                e=row.get(j,0)-a*c
                if p:e%=p
                if e:row[j]=e
                elif j in row:del row[j]
    dims=[0]*(D+1)
    for i,v in enumerate(B):
        if i not in pivots:dims[weight(v,weights)]+=1
    return len(data),len(B),len(pivots),sum(dims),dims
if __name__=='__main__':
    print(sparse_local(eqs(),19))

