"""Projective local tests at the even square direction and finite even locus."""
from centered_system import system,W6
from special_bal14 import sparse_odd
from square28 import sparse_local
from local14 import weight
from flint import fmpq_mpoly_ctx
def infinity(a,b,sym=2):
    R,w,F,G=system(a,b)
    names=('z','v','t','l') if len(w)==4 else ('z','v','t','l','m')
    S=fmpq_mpoly_ctx.get(names)
    z,v,t,l,*r=S.gens()
    q=[S.constant(2),1+v,t,l]+r if sym==2 else [v,S.constant(1),t,l]+r
    fs=[]
    for f,d in zip(F,W6):
        Y=S.from_dict({(d-weight(k,w),)+tuple(v for i,v in enumerate(k) if i!=(0 if sym==2 else 1)):c*(2**k[0] if sym==2 else 1) for k,c in f.to_dict().items()})
        fs.append(Y.compose(z,q[1 if sym==2 else 0],t,l,*r))
    return fs
def finite(a,b):
    R,w,F,G=system(a,b)
    v=R.gens()
    p=[v[0]-16,v[1]+120,v[2],v[3]-560]+list(v[4:])
    return [f.compose(*p) for f in F]
if __name__=='__main__':
    for a,b in [(10,17),(11,16)]:
        h=infinity(a,b)
        w=(1,2,3,2)
        print('inf',a,[min(weight(t,w) for t in f.monoms()) for f in h])
        print(sparse_odd(h,13,w,(1,0,1,0)))
        if a==11:
            print('finite',a)
            print(sparse_local(finite(a,b),5,(1,1,1,1)))

