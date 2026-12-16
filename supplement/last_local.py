"""Finite exceptional points for the last multiplication zero branch."""
from lastgate import zero,forms
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,ctx
from math import comb
from square28 import sparse_local
from special_bal14 import sparse_odd
from local14 import weight
from joint12 import modlow
ctx.threads=1
def middle(a=13,prime=0,selector=zero):
    names=('a','b','e','c','f','g')
    R=nmod_mpoly_ctx.get(names,prime) if prime else fmpq_mpoly_ctx.get(names)
    A,B,E,C,F,g=R.gens()
    Z=R.constant(0)
    D=Z
    if a==12:
        D=2*(C+F)-g*(23*2*R.constant(1)/52+23*R.constant(1)/24)
        t=-2*(C+F)+g*23/26
    else:t=Z
    p=[Z]*33
    for i,n,y in [(0,16,R.constant(1)),(0,15,A),(0,14,B),(0,13,C),(0,12,D),(1,14,E),(1,13,F),(1,12,t)]:
        for j in range(n+1):p[2*j+i]+=y*((-1)**(n-j)*comb(n,j))
    for j in range(a):p[2*j+1]+=g*((2*a-1)*(-1)**(a-1-j)*comb(a-1,j))/(2*j+1)
    assert all(not sum(comb(j,k)*p[j] for j in range(k,33)) for k in range(1,26-a))
    return selector(p[::-1])
def special13(d,p):
    w=(1,2,2,3,3,9)
    F=list(middle(13).values())
    if p:F=modlow(F,w,d,p)
    return sparse_odd(F,d,w,(0,0,1,0,1,1),p)
if __name__=='__main__':
    for d in (14,16,18):
        print(d,special13(d,1009),flush=True)

def special12(d,p=0):
    F=middle(12)
    a,b,e,c,v,g=F[9].context().gens()
    H=[f.compose(a,b,e,c,v-c,g) for f in F.values()]
    w=(1,2,2,3,4,9)
    if p:H=modlow(H,w,d,p)
    return sparse_local(H,d,w,p)

