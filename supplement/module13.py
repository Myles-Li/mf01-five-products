"""Remaining multiplication table for c and u over the two-parameter base a,t."""
from depressed13 import reduced,reduce_c2,univar
from flint import fmpq,nmod_mpoly_ctx,nmod_mat,fmpq_mat
def make_table(H,F):
    a,t,c,u=H.gens()
    P,Q,R,S,T=reduce_c2(F)
    # P_c^2 = -3/8; S_cu= 5/16; T_u^2=-9/256
    C=c*c+P*8/3
    V=c*u-S*16/5
    def remove_cu(f,V=V):
        return f-f.derivative(2).derivative(3)*(c*u-V)
    U=remove_cu(u*u+T*256/9)
    def vec(f):
        x=f.derivative(2);y=f.derivative(3);z=f-x*c-y*u
        assert all(max(p.degrees()[2:])<=0 for p in (z,x,y))
        return z,x,y
    C,V,U=map(vec,(C,V,U))
    def prod(r,b):
        return tuple(r[0]*v+r[1]*x+r[2]*y for v,x,y in zip((0,1-b,b),(C,V)[b],(V,U)[b]))
    Q=vec(remove_cu(Q))
    R=vec(R)
    def associator(r,s):
        return tuple(x-y for x,y in zip(prod(r,1),prod(s,0)))
    A=associator(C,V)
    B=associator(V,U)
    return (C,V,U),((7,R),(9,Q),(11,A),(13,B)),prod

def module_rows():
    H,F=reduced()
    tables,rs,prod=make_table(H,F)
    rows=[]
    for w,r in rs:
        for d,v in [(w,r),(w+3,prod(r,0)),(w+5,prod(r,1))]:
            assert all(all(a+t<=d-j for a,t,c,u in f.monoms())for j,f in zip((0,3,5),v))
            rows.append((d,v))
    return sorted(rows,key=lambda e:e[0])

def matrix(rows,D,p):
    cols=[(i,a,w-o-a) for w in range(D+1) for i,o in enumerate([0,3,5]) for a in range(w-o+1)]
    ix={c:i for i,c in enumerate(cols)}
    # sorted weighted degree then t first
    def coeff(c):return int(c.p)*pow(int(c.q),-1,p)%p if p else c
    M=[]
    for d,r in rows:
        vals=[(j,a,t,coeff(b)) for j,f in enumerate(r) for (a,t,_,_),b in f.to_dict().items()]
        for k in range(D-d+1):
            for x in range(k+1):
                v=[0]*len(cols)
                for j,a,t,b in vals:v[ix[j,x+a,k-x+t]]=b
                M.append(v)
    return cols,nmod_mat(M,p) if p else fmpq_mat(M)
def det(r,s,t):
    x,y,z=r
    return x*(s[1]*t[2]-s[2]*t[1])+y*(s[2]*t[0]-s[0]*t[2])+z*(s[0]*t[1]-s[1]*t[0])
if __name__=='__main__':
    rows=module_rows()
    for d,r in rows:print(d,[len(f) for f in r])
    for D in [20,24,26,28,30,32,34]:
        C,M=matrix(rows,D,1009)
        print(D,M.nrows(),M.ncols(),M.ncols()-M.rank(),flush=True)

