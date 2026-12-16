"""Relative nine-term basis for score 170. Here Lambda=e."""
from probe import *
def normalized(level=1):
    raw=[f.subs({'e':level})for f in F.values()]
    return 0*z+level,raw
def split(p):
    # Slots c,g are t,u; the four parameter slots are z,a,b,d.
    pairs={}
    for m,v in p.to_dict().items():
        assert not m[5]
        key=m[3],m[6]
        k=(m[0],m[1],m[2],0,m[4],0,0)
        pairs.setdefault(key,{})[k]=int(v)
    return {k:T.from_dict(mp)for k,mp in pairs.items()}

def prepare(extra=False,level=1):
    ee,raw=normalized(level)
    theta=raw[0].derivative(6)
    assert theta.derivative(3)==2
    cc=c-theta.subs({'c':0})/2
    cc0=(z,a,b,cc,d,nil,g)
    r=raw[0].compose(*cc0)/2-c*g
    assert not r.derivative(6) and split(r)[(3,0)]==10
    rho=r.subs({'c':0})
    assert not (r-rho)%c
    gg=g-(r-rho)//c
    args=(z,a,b,cc,d,nil,gg)
    assert raw[0].compose(*args)==2*(c*g+rho)
    rel=split(raw[2].compose(*args)/8)
    def add(r,ij,v):
        p=r.get(ij,nil)+v
        if p:r[ij]=p
        elif ij in r:del r[ij]
    def mixed(r):
        tmp={}
        for (i,j),v in r.items():
            m=min(i,j)
            add(tmp,(i-m,j-m),v*(-rho)**m)
        return tmp
    def poly(r):return sum((v*c**i*g**j for (i,j),v in r.items()),nil)
    rel=mixed(rel)
    assert rel[(0,3)]==1 and rel[(6,0)]==7
    assert all(i+2*j<=6 and i*j==0 for i,j in rel)
    # u^3+alpha u^2+beta u+V(t), V_6=4/8=7.
    aux=mixed({(i+1,j):v for (i,j),v in rel.items()})
    assert aux[(7,0)]==7
    assert not (poly(aux)-c*poly(rel))%(c*g+rho)
    rel3={ij:-v for ij,v in rel.items() if ij!=(0,3)}
    rel7={ij:-v/7 for ij,v in aux.items() if ij!=(7,0)}
    basis=[(i,0)for i in range(7)]+[(0,1),(0,2)]
    def reduce_pairs(r):
        r=mixed(r)
        while True:
            piv=max((ij for ij in r if ij not in basis),key=lambda ij:(ij[0]+2*ij[1],ij[1]),default=None)
            if piv is None:break
            value=r.pop(piv)
            i,j=piv
            if j>=3:j-=3;rep=rel3
            else:assert i>=7;i-=7;rep=rel7
            for (x,y),v in rep.items():
                k,l=x+i,y+j
                m=min(k,l)
                add(r,(k-m,l-m),value*v*(-rho)**m)
        return [r.get(ij,nil)for ij in basis]
    def matmul(U,v):
        return [sum((col[i]*v[j]for j,col in enumerate(U) if v[j] and col[i]),nil) for i in range(9)]
    ct=[reduce_pairs({(i+1,j):one})for i,j in basis]
    cu=[reduce_pairs({(i,j+1):one})for i,j in basis]
    for i in range(9):
        assert matmul(ct,cu[i])==matmul(cu,ct[i])==[-rho if i==j else nil for j in range(9)]
    def makeblock(pol):
        val=reduce_pairs(split(pol.compose(*args)))
        block=[val]
        for i in range(6):block.append(matmul(ct,block[-1]))
        block.append(matmul(cu,val))
        block.append(matmul(cu,block[-1]))
        return block
    def matrix():
        for i in (1,3,4,5):yield makeblock(raw[i])
    return ee,args,ct,cu,matrix,None,makeblock
