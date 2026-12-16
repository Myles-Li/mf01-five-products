"""Independent top check, relation rank at one point, and exact known roots."""
from fiber_actions import *
from centered_system import coeffs
from math import prod
def test(a,b,p=103):
    r,n,A,K=at(a,b,(1,2,3),p)
    ranks,_=closure(A,K,p)
    assert ranks[-1]==n and len(ranks)==2
    print('full example',a,b,ranks,flush=True)
    i,j=(12,20) if a<=12 else (16,16)
    P=coeffs(i+1,j+1,7)
    assert i>=a and j>=b and i%4==j%4==0
    w,B,*_=core(33-a-b)
    r,n,A,K=at(a,b,tuple(P[t]%p for t in (1,2,4)),p)
    vec=nmod_mat([[prod(P[i]**m for i,m in zip(w,t))%p]for t in B],p)
    assert vec[0,0]==1 and not (K*vec).rank()
    for T,i in zip(A,w):assert T*vec==vec*(P[i]%p)
    ranks,_=closure(A,K,p)
    assert ranks[-1]<n
    print('equal endpoints test',a,b,ranks,flush=True)
if __name__=='__main__':
    for n in (6,7):
        w,B,rules,hist=core(n)
        print('core',n,len(B),len(rules),hist,flush=True)
    verify_cases()
    for a,b in cases:test(a,b)
