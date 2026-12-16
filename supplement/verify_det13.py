"""Conditional exclusion of (13,13) with p1=0, both last-gate branches.
Python-flint + MSVC binaries. Use --global to replay the finite-field transfer.
"""
import sys,os
from flint import fmpq_mat,ctx
from local14 import mons,weight
from local_reduced import W,reduce_system,low
from local_syz import syz_matrix,d,odd,eps
from high_excess import top_data
from tail_lift import chart
from square28 import sparse_local
from special_bal14 import sparse_odd
from last_local import middle
from lastgate import inputs,forms
from centered_system import system
from transfer_test import transfer,lift,cycle
from quartic6 import chart as quartic
from module13 import det
ctx.threads=1
if not __debug__: raise RuntimeError("enable assertions")

def finite():
    full=reduce_system(28)
    assert tuple(map(low,full))==d
    for D in (11,22):
        short=reduce_system(D)
        for i,(f,h) in enumerate(zip(full,short)):
            assert all(odd(m)==eps[i] for m in f.monoms())
            assert {m:v for m,v in f.to_dict().items() if weight(m,W)<=D}=={m:v for m,v in h.to_dict().items() if weight(m,W)<=D}
    _,_,J,E,L=middle(13,selector=forms)
    orders=(1,2,2,3,3,10)
    for vec,mw in [(J,5),(E,9),(L,18)]:
        assert all(weight(t,orders)>=mw for h in vec for t in h.monoms())
    assert sum(odd(m) for m in mons(28,W))==5018
    dim=lambda D:sum(sum(odd(m)!=r for m in mons(D-k,W)) for k,r in zip(d,eps))
    assert dim(27)==5135 and dim(28)==6252
    L=syz_matrix(27)
    assert len(L)==5135-1223
    src,ix,dst,terms=top_data(28,28)
    M=fmpq_mat(len(dst),len(src))
    for k,(i,m) in enumerate(dst):
        for a,v,_ in terms[i]:
            M[k,ix[tuple(x+y for x,y in zip(a,m))]]=v
    rk=M.rank()
    assert (len(dst),len(src),rk)==(1117,708,704)
    count=5018-(6252-1223-(1117-rk))
    print("top exact",len(dst),len(src),rk,"finite lower bound",count,flush=True)
    assert count==402
    return count

def boundary():
    F,w=chart(13,True,27,True,True)
    A=sparse_local(F,27,w)
    assert A[:4]==(105,210,105,105)
    F,w=chart(13,False,35,True,True)
    B=sparse_odd(F,35,w,(0,0,1))
    assert B[:4]==(308,378,266,112)
    C=quartic(4)
    assert C==2
    print('boundary',A[:4],B[:4],C,flush=True)
    return A[3]+B[3]+C

def high_forms(a=13):
    R,w,P=inputs(a,26-a,(1,))
    FF,L,j,e,l=forms(P)
    assert list(FF.values())==system(a,26-a,(1,))[2]
    # Rebuild by derivative recurrence and long division in ascending order.
    def fractional(q,n):
        h=[P[0]]
        for k in range(1,n+1):
            h.append(sum(((q+1)*i-q*k)*P[i]*h[k-i] for i in range(1,k+1))/(q*k))
        return h[::-1]
    S=fractional(2,16); B=fractional(4,8)
    def sq(a,i):return sum(a[k]*a[i-k] for k in range(max(0,i+1-len(a)),min(i+1,len(a))))
    assert not B[7]
    J=[sq(B,i)-S[i] for i in range(9)]
    G=[sq(S,i)-P[32-i] if i>0 else P[0]*0 for i in range(16)]
    H=[P[0]*0]*5
    for i in range(4,0,-1):
        H[i]=G[i+8]
        for k in range(9):G[i+k]-=B[k]*H[i]
    def proj(a):return [a[i]-a[8]*B[i] for i in (6,5,3)]
    assert H[1:][::-1]==L and proj(J)==j and proj(G)==e and proj([sq(H,i) for i in range(9)])==l
    for i,v in enumerate((j,e,l)):
        for r,h in zip((10,11,13),v):
            assert all(weight(m,w)<=r+16*i and (weight(m,w)-r)%(2 if a==13 else 1)==0 for m in h.monoms())
    print('input, root coefficients and three last columns checked',flush=True)

def global_check():
    out=lift(103,D=89)
    assert all(any(t.startswith(f'{i} dim_bound 0 ') for t in out.splitlines()) for i in range(77,90,2))
    maps=transfer(103)
    v=cycle(maps,second=None)
    assert v.returncode==0 and 'invertible 2344 ' in v.stdout and 'first rank 1723 left 621 ' in v.stdout

if __name__=='__main__':
    os.makedirs('tmp',exist_ok=True)
    high_forms()
    assert finite()+boundary()==621
    if '--global' in sys.argv:global_check()
    else:print('global transfer omitted')
