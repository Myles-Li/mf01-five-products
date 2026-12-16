"""Characteristic zero local data for the entire six-equation intersection."""
from tail_lift import chart
from square28 import sparse_local
from special_bal14 import sparse_odd
from joint12 import modlow
from last_local import middle
from lastgate import forms
from local14 import weight
from flint import fmpq_mat,ctx
ctx.threads=1
def data(a=13):
    return middle(a,selector=lambda P: forms(P)[0])
def local13(d,p=0):
    w=(1,2,2,3,3,9)
    fs=list(data().values())
    if p:fs=modlow(fs,w,d,p)
    return sparse_odd(fs,d,w,(0,0,1,0,1,1),p)
def inf13(large,D,p=0):
    F,w=chart(13,large,D,True)
    if p:F=modlow(F,w,D,p)
    print('orders',[(len(f),min(weight(t,w) for t in f.monoms())) for f in F])
    return sparse_local(F,D,w,p) if large else sparse_odd(F,D,w,(0,0,1),p)
if __name__=='__main__':
    print(inf13(True,22))
    print(inf13(False,33,1009))
    for d in [18,21,23]:
        print(d,local13(d,1009),flush=True)
