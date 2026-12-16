"""Final homogeneous layer over Q for the finite-centre (12,14) jet."""
from syzygy12 import setup,group,d
from flint import fmpz_mat
from math import lcm,gcd

def matrix(G,k=28,order=(4,3,2,1,0)):
    columns=sorted(group(k),key=lambda m:tuple(m[i]for i in order))
    ix={m:i for i,m in enumerate(columns)}
    rows=[]
    for j,f in enumerate(G):
        den=lcm(*(int(c.q)for c in f.coeffs()))
        F=[(m,int(c*den))for m,c in f.to_dict().items()]
        for t in group(k-d[j]):
            rows.append({ix[tuple(x+y for x,y in zip(m,t))]:c for m,c in F})
    return len(columns),rows
def block(lo,hi,order=(4,3,2,1,0)):
    from local12six import reduced,weight,W
    G=reduced(11+hi-lo)
    columns=[m for k in range(hi,lo-1,-1)
             for m in sorted(group(k),key=lambda m:tuple(m[i]for i in order))]
    ix={m:i for i,m in enumerate(columns)}
    rows=[]
    for k in range(hi,lo-1,-1):
        for j,f in enumerate(G):
            den=lcm(*(int(c.q)for c in f.coeffs()))
            F=[(m,int(c*den))for m,c in f.to_dict().items() if weight(m,W)<=d[j]+hi-k]
            for t in group(k-d[j]):
                rows.append({ix[tuple(x+y for x,y in zip(m,t))]:c for m,c in F})
    return len(columns),rows
def reduce_matrix(N,rows,depth=0):
    piv={}
    left=[]
    for row in rows:
        i=max(row)
        if i in piv:left.append(row);continue
        piv[i]=row
    rest={}
    ix={m:i for i,m in enumerate(j for j in range(N)if j not in piv)}
    # Integer representation of each eliminated variable: numerator / denominator.
    def project(row):
        den=lcm(*(rest[i][1]for i in row))
        r={}
        for i,c in row.items():
            v,w=rest[i];a=c*(den//w)
            for j,x in v.items():r[j]=r.get(j,0)+a*x
        return {i:a for i,a in r.items()if a},den
    for i in range(N):
        if i not in piv:rest[i]=({ix[i]:1},1);continue
        row=piv[i].copy();b=row.pop(i)
        r,e=project(row)
        g=gcd(e*b,*r.values())
        rest[i]=({j:c//g for j,c in r.items()},-b*e//g)
    L=[]
    for row in left:
        r,e=project(row)
        if r:
            g=gcd(*r.values())
            L.append({j:c//g for j,c in r.items()})
    if depth>0 and len(ix)>160 and len(piv)>8:
        return reduce_matrix(len(ix),L,depth-1)
    A=fmpz_mat(len(L),len(ix))
    for i,row in enumerate(L):
        for j,c in row.items():A[i,j]=c
    return A
if __name__=='__main__':
    G,I=setup()
    N,rows=matrix(G)
    print('source',N,len(rows),flush=True)
    B=reduce_matrix(N,rows)
    print('projected',B.ncols(),B.nrows(),flush=True)
    print('dim',B.ncols()-B.rank(),flush=True)
