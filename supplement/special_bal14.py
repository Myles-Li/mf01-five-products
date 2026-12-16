"""Odd local component at (x^2-1)^16. Rank lower bounds on the part
invisible on the square locus, using only square-root polynomial points.
"""
from flint import fmpq_mpoly_ctx,ctx,nmod_mpoly_ctx
from math import comb
from square28 import coeff
from local14 import weight,mons
ctx.threads=1
def sij(i,j,k):
    def binom(a,b):
        return comb(a,b) if a>=0 else (-1)**b*comb(-a+b-1,b)
    return sum((-1)**l*binom(4-i,l)*binom(4-j,k-l) for l in range(k+1))
def equations(p=0):
    names=('r','h','s','k')
    R=fmpq_mpoly_ctx.get(names) if p==0 else nmod_mpoly_ctx.get(names,p)
    r,h,s,k=R.gens()
    U=[r+h,s+k]
    V=[r-h,s-k]
    y=coeff(U,2,10)
    z=coeff(V,2,10)
    u=coeff(U,4,9)
    v=coeff(V,4,9)
    f=sum(u[i]*v[j]*sij(i,j,9-i-j) for i in range(10) for j in range(10-i))
    delta=4*s-(r*r+h*h)
    eps=4*k-2*r*h
    return [y[9]+z[9],y[9]-z[9],y[10]+z[10],y[10]-z[10],f],[delta,eps,f]
def sparse_odd(fs,D,w=(1,1,2,2),parity=(1,0,0,1),p=0):
    def odd(t):return weight(t,parity)%2
    B=sorted(mons(D,w),key=lambda v:(weight(v,w),v))
    ix={t:i for i,t in enumerate(t for t in B if odd(t))}
    pivots={}
    rows=[]
    for f in fs:
        vals=[(v,int(c) if p else c,weight(v,w)) for v,c in f.to_dict().items() if weight(v,w)<=D]
        if not vals:continue
        low=min(v[2] for v in vals)
        par=odd(vals[0][0])
        assert all(odd(v)==par for v,c,j in vals)
        for t in B:
            d=weight(t,w)
            if d>D-low:break
            if odd(t)!=par:rows.append((d+low,t,vals,d))
    rows.sort(key=lambda a:a[0],reverse=True)
    for _,t,vals,d in rows:
        row={ix[tuple(x+y for x,y in zip(t,v))]:c for v,c,j in vals if j+d<=D}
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
    for v,i in ix.items():
        if i not in pivots:dims[weight(v,w)]+=1
    return len(rows),len(ix),len(pivots),sum(dims),dims
if __name__=='__main__':
    F,H=equations(79)
    print([min(weight(v,(1,1,2,2)) for v in h.monoms()) for h in F])
    for D in [18,20,22,24]:
        f=sparse_odd(F,D,p=79)
        g=sparse_odd(H,D,p=79)
        print(D,f[:4],g[:4],f[3]-g[3],[x-y for x,y in zip(f[4],g[4])],flush=True)

def localfull(p=79):
    names=('r','h','s','k','g')
    R=fmpq_mpoly_ctx.get(names) if p==0 else nmod_mpoly_ctx.get(names,p)
    r,h,s,k,g=R.gens()
    # M=(x^2-1)^2*(1+(r+h)/(x-1)+(r-h)/(x+1)+(s+k)/(x-1)^2+(s-k)/(x+1)^2)
    M=[R.constant(1),2*r,-2+2*h+2*s,-2*r+4*k,1-2*h+2*s]
    def H(i,m):
        return (-1)**(i//2)*comb(m,i//2) if 0<=i<=2*m and i%2==0 else 0
    P=[sum(q*H(i-j,14) for j,q in enumerate(M))+g*H(i-5,13)*27/(32-i) for i in range(26)]
    from quartic28 import evaluate
    return evaluate(P)


