"""Homogeneous coordinates for the unequal pair (12,14) with p1=p3=0."""
from centered_system import system,W6
from flint import fmpq_mpoly_ctx
from local14 import weight
from square28 import sparse_local
from special_bal14 import sparse_odd
def finite12():
    R,w,F,G=system(12,14)
    a,b,f,c,l=R.gens()
    return [h.compose(a-16,b-15*a+120,f,c+105*a-14*b-560,l-13*f) for h in F]
def inf12():
    F=finite12()
    S=fmpq_mpoly_ctx.get(('z','v','f','c','l'))
    z,v,f,c,l=S.gens()
    fs=[]
    for d,h in zip(W6,F):
        # A fixed at 2, B=1+v.
        Y=sum(2**i*z**(d-2*i-4*j-5*k-6*r-7*s)*(1+v)**j*f**k*c**r*l**s*q for (i,j,k,r,s),q in h.to_dict().items())
        fs.append(Y)
    return fs
def modlow(F,w,d,p=1009):
    R=F[0].context()
    return [R.from_dict({v:int(k.p)*pow(int(k.q),-1,p)%p for v,k in h.to_dict().items() if weight(v,w)<=d}) for h in F]
def checkinf(D,p=0):
    F=inf12()
    w=(1,2,5,2,5)
    if p:F=modlow(F,w,D,p)
    L=sparse_odd(F,D,w,(1,0,1,0,1),p)
    return L[:4],L[3]-D,L[4]
if __name__=='__main__':
    print(inf12()[0])
    for D in [15,17,19,21,23]:
        print(D,checkinf(D,1009),flush=True)

def checkfin(D,p=0,e=5):
    F=finite12()
    R=F[0].context()
    a,b,f,v,g=R.gens()
    w=(1,2,3,4,e)
    H=[h.compose(a,b,f,v-f,-2*v+23*g/26) for h in F]
    if p:H=modlow(H,w,D,p)
    L=sparse_local(H,D,w,p)
    def N(d):return sum(d+1-2*i for i in range(d//2+1))
    return L[:4],L[3]-N(D)+N(D-9),L[-1]

