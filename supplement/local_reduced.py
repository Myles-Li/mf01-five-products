"""The five-variable odd local system. The f19+7 f17 relation
has a unit coefficient on g and no other order-nine term."""
from sixlocal import data
from flint import fmpq_mpoly_ctx,fmpq,ctx
from local14 import weight,mons
ctx.threads=1
W=(1,2,2,3,3)
parity=(0,0,1,0,1)
def reduce_system(D):
    F=data()
    R=F[17].context()
    A,B,E,C,Y,g=R.gens()
    G=F[19]+7*F[17]
    assert all(weight(m,W+(10,))>=10 for m in G.monoms())
    def short(h,cap):
        return R.from_dict({m:v for m,v in h.to_dict().items() if weight(m,W+(10,))<=cap})
    J=G.derivative(5)(0,0,0,0,0,0)
    assert J==fmpq(-135168,96577)
    def atg(h,t):
        v=R.constant(0)
        for j in range(min(h.degrees()[-1],D//10),-1,-1):
            coeff=R.from_dict({m[:-1]+(0,):v for m,v in h.to_dict().items() if m[-1]==j})
            cap=D-j*10
            if not v.is_zero():
                k=min(weight(m,W+(10,)) for m in v.monoms())
                v=short(v*short(t,cap-k),cap)
            v+=short(coeff,cap)
        return v
    h=g-G/J
    t=R.constant(0)
    for _ in range(D-8):
        y=atg(h,t)
        if y==t:break
        t=y
    assert not atg(G,t)
    fs=[atg(F[j],t) for j in (9,18,17,21,25)]
    fs[3]=fs[3]-21*fs[2]
    fs[4]=fs[4]-105*fs[2]+35*A*fs[2]/2-80*fs[3]/63
    T=fmpq_mpoly_ctx.get(('a','b','e','c','f'))
    return [T.from_dict({m[:-1]:v for m,v in h.to_dict().items()}) for h in fs]
def low(h):return min(weight(m,W) for m in h.monoms())
if __name__=='__main__':
    for h in reduce_system(19):
        r=low(h)
        print(r,len(h),[(k,v) for k,v in h.to_dict().items() if weight(k,W)==r][:2],flush=True)
