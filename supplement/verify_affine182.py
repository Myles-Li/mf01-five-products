"""Use the two odd rows of the last three conics at the two simple affine strata."""
from finite_even13 import at_U0,series_P,determinant,fmpq_mpoly_ctx
from frob_square import quad_lambda
from frob_even import calc
from finite_delta182 import forms
if not __debug__:raise RuntimeError("enable assertions")

def U0():
    T=fmpq_mpoly_ctx.get(('v','h'));v,h=T.gens();o=h*0
    P=series_P(-32*h+64*h*h,v,32*h,-128*h*h,28*v*h,o)
    assert all(not f%(h**3) for col in forms(P)[2:]for f in col)
    d,M,strip=at_U0(True)
    v,=d.context().gens()
    g=(v+8)*(v*v+3*v+10)
    assert d==10*v**8*g
    j,e,q,k,f,p=[strip(determinant(M[1:5]+[r]))%g for r in M[5:]]
    A=(j*p-k*q)**2-4*(j*f-k*e)*(e*p-q*f)
    assert A%g==v*v+11*v+10 and A.gcd(g)==1
    print("U zero: projected odd conics", [j,e,q,k,f,p],"resultant",A%g)

def simple():
    T,H,M,C,J=calc()
    def sub(f):return int(f(0,-1,0,0))
    assert [sub(f) for f in J]==[0,1,0]
    N=[[sub(f)for f in row] for row in M]
    assert determinant(N)%13==0
    v=[1,1,11,0,0]
    assert all(sum(f*c for f,c in zip(row,v))%13==0 for row in N)
    assert any(f%13 for col in quad_lambda(N)for f in col)
    W=[sum(sub(f)*c for f,c in zip(row,v))%13 for row in C]
    assert W[0]==8 and W[2]==2
    print("simple point: kernel",v,"odd rows",W)
if __name__=="__main__":
    simple()
    U0()

