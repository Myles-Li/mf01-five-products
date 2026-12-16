"""Check the p1=p3=0 subcase with six derivative parameters in exact arithmetic."""
from centered_system import system,W6,full
from centered_local import infinity,finite
from special_bal14 import sparse_odd
from square28 import sparse_local
from tail28 import K,K3
from flint import fmpq_poly,fmpq
from layer_audit import coefficients
if not __debug__:raise RuntimeError('enable assertions')
def verify(a,b):
    R,w,F,G=system(a,b)
    assert w==(2,4,5,6) and G
    # Lowest odd survivor of the even locus is at p6=0 and z=0.
    fs=infinity(a,b)
    z=fs[0].context().gens()[0]
    s=(1,2,3,2);par=(1,0,1,0)
    data=sparse_odd(fs,13,s,par)
    assert data[:4]==(426,171,164,7) and data[-1]==[i%2 for i in range(14)]
    # All seven odd powers of z are independent since z^13 survives.
    assert sparse_odd(fs+[z**13],13,s,par)[3]==6
    d=0
    if a==11:
        H=finite(a,b)
        q=sparse_local(H,2,(1,1,1,1))
        assert q[:4]==(26,15,9,6)
        d=6
        assert not G(-16,120,0,-560)
    assert G.degrees()[-1]==1
    x=fmpq_poly([0,1])
    y=coefficients({2:1,4:x},2,18)
    assert y[18]*65536==K and K.gcd(K.derivative()).degree()==0
    assert K3(fmpq(1,4))!=0
    assert coefficients({2:x,4:1},2,18)[18][1]!=0
    print(a,b,'finite',d,'symmetric',data[:4],'other directions',7,flush=True)
    out=full(a,b,79)
    print(out.splitlines()[-1],flush=True)
    assert out.strip().endswith('weight 79 columns 10336 codimension at most '+str(14+d))
if __name__=='__main__':
    for a,b in [(10,17),(11,16)]:verify(a,b)
