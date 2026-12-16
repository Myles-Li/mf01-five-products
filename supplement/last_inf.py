"""Local boundary calculations with selected equations at infinity.
Direct substitution p2=2 and p4=1+v. For centred a=b, homogenizer z=half-distance^2.
"""
from lastgate import inputs,zero
from flint import fmpq_mpoly_ctx
from local14 import weight
from special_bal14 import sparse_odd
from joint12 import modlow
def sym_eq(a,b,func=zero):
    R,W,P=inputs(a,b,(1,))
    h=2 if a==b else 1
    T=fmpq_mpoly_ctx.get(('z','p3','v','p5','p6','p7'))
    z,p3,v,p5,p6,p7=T.gens()
    F=[]
    for d,f in func(P).items():
        assert all((d-weight(m,W))%h==0 for m in f.monoms())
        F.append(sum(2**i*z**((d-weight((i,j,k,l,r,s),W))//h)*p3**j*(1+v)**k*p5**l*p6**r*p7**s*c
                     for (i,j,k,l,r,s),c in f.to_dict().items()))
    return F
def trunc(a,D,p):
    b=26-a
    w=(2 if a==13 else 1,3,2,3,2,3)
    fs=sym_eq(a,b)
    if p:fs=modlow(fs,w,D,p)
    if a==13:return sparse_odd(fs,D,w,(0,1,0,1,0,1),p)
    from square28 import sparse_local
    return sparse_local(fs,D,w,p)
if __name__=='__main__':
    for d in (11,13,15):
        print(d,trunc(13,d,1009),flush=True)

