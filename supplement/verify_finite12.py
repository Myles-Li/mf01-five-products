"""Bound the number of complex monic centred candidates, modulo constants."""
import sys
from syzygy12 import setup,per,group,W,d
from local12six import source,low,reduced
from lastgate import forms
from last_local import middle
from local14 import weight
from verify_last12 import curves,orientation
from tail_lift import chart
from special_bal14 import sparse_odd
from square28 import sparse_local
from quartic12 import quartic
from verify_rect12 import sections,high_forms,even_check,transfer
if not __debug__:raise RuntimeError('enable assertions')

def finite_bound():
    F=source()
    G=F[19]+7*F[17]
    H=[F[9],F[18],F[17],F[21]-21*F[17],F[25]-105*F[17]+35*F[9].context().gens()[0]*F[17]/2]
    H[-1]-=80*H[3]/63
    p=G.derivative(5)(*[0]*6)
    assert p and low(G)==10
    for i,h in enumerate(H):
        q=h-h.derivative(5)(*[0]*6)*G/p
        assert low(q)>=d[i]
    assert [low(f) for f in reduced(11)]==list(d)
    _,_,j,e,l=middle(12,selector=forms)
    R=j[0].context()
    a,b,E,C,V,g=R.gens()
    for col,r in zip((j,e,l),(5,9,18)):
        assert all(low(h.compose(a,b,E,C,V-C,g))>=r for h in col)
    # Compute the independent dependencies by their first nonzero degrees.
    H,I=setup()
    rows=cols=dim=0
    for k in range(29):
        col=len(group(k));cols+=col
        row=sum(len(group(k-j))for j in d);rows+=row
        dim+=per(k,I) if k>=14 else col-row
    print('finite columns, rows, dependencies, lower',cols,rows,dim+rows-cols,dim,flush=True)
    assert (cols,rows,dim)==(8283,9956,939)
    N=lambda t:sum(t+1-2*i for i in range(t//2+1))
    overlap=2*N(28)-N(19)-N(23)-29
    assert overlap==155
    return dim-overlap

def tails():
    F,w=chart(12,True,27,True,True)
    A=sparse_local(F,27,w)
    assert A[:4]==(196,406,196,210)
    C=quartic(15)
    assert len(C)==21
    print('large tail and quartic verified',flush=True)
    F,w=chart(12,False,41,True,True)
    B=sparse_odd(F,41,w,(1,0,1))
    print('small tail',B[:4],flush=True)
    assert B[:4]==(985,1260,866,394)
    return (A[3]-28)+(B[3]-41)+(len(C)-8)

def weights():
    k=3794;D=83+4*k
    def num(w,t):
        H=[1]+[0]*t
        for j in w:
            for i in range(j,t+1):H[i]+=H[i-j]
        return H[t]
    general=[num(w,D-a)-num(w,D-a-b)for w,a,b in
                 [((1,2,4),0,18),((2,4,6),7,18),((1,2,3),3,6)]]
    assert general==[173+9*k,55+3*k,80+4*k]
    jet=thick=0
    for i in range(14,k+17):
        assert 2+2*i>28 and D-4*i>15 and D-3-4*i>=0
        assert D-3-4*i+i>41
        jet+=1
    for j in range(1,4):
        for i in range(29-2*j,2*k+21):
            assert 2*j+i>28 and D-2*i-3*j>=0
            assert D-2*i>41 and D-2*i-3*j+1>27 and i-1>15
            thick+=1
    assert jet==k+3 and thick==6*k-12
    print('D',D,'general',general,'jet',jet,'thick',thick,flush=True)
    return sum(general)+jet+thick+28
if __name__=='__main__':
    high_forms(12);even_check();curves();orientation()
    a=finite_bound()+weights()
    if '--quick' in sys.argv:sys.exit(0)
    sections()
    b=tails()
    upper=1675+23*3794
    assert upper-a-b==16
    print('upper',upper,'accounted',a+b,'left',upper-a-b,flush=True)
    if '--global' in sys.argv:transfer()
    else:print('transfer omitted, see verify_rect12.py --global')

