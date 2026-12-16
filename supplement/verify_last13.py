"""Conditional exclusion at (13,13): p1=0, last degree-eight difference zero."""
from lastgate import inputs,zero,run,write
from last_local import special13
from tail_lift import chart
from square28 import sparse_local
from special_bal14 import sparse_odd
from centered_system import system
from flint import ctx
import sys
ctx.threads=1
if not __debug__:raise RuntimeError("enable assertions")
def main():
    R,w,P=inputs(13,13,(1,))
    F=zero(P)
    assert all(F[k]==v for k,v in zip((9,17,18,19,21,25),system(13,13,(1,))[2]))
    path='tmp/lzero13-13.txt'
    write(path,F,w,79,h=2)
    A=special13(18,0)
    print('finite',A[:4],flush=True)
    assert A[:4]==(954,928,686,242)
    y,s=chart(13,True,18)
    B=sparse_local([f for f in y if f],18,s)
    print('generic cubic chart',B[:4],flush=True)
    assert B[:4]==(21,100,21,79)
    y,s=chart(13,False,25)
    C=sparse_odd(y,25,s,(0,0,1))
    print('even chart',C[:4],flush=True)
    assert C[:4]==(79,150,77,73)
    for i in range(10):
        for j in range(19-2*i):
            h=next(k for k in range(1,10,2) if 2*(i+j)+3*k>25)
            assert (75-2*i-4*j-3*h)%2==0 and 2*i+4*j+3*h<=75
    assert sum(L[3] for L in (A,B,C))==394
    if '--global' in sys.argv:
        out=run(path,w,75,h=2)
        print(out.splitlines()[-1])
        assert out.strip().endswith('weight 75 columns 69092 codimension at most 394')
    else:print('global rank omitted')
if __name__=='__main__':main()
