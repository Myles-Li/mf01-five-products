"""Small checks after splitting off both degree-six terms of P."""
from audit_infty_triple import gate, cubic, red, x, Q, Mat, Tmatrix, critical
from flint import fmpq_mpoly_ctx
if not __debug__:raise RuntimeError("assertions required")
h,z,n=fmpq_mpoly_ctx.get(('h','z','n')).gens()
c=1-z**13*(1+h**26)
for N,M,target in [(1,1,c),(0,26*h,(1-z**13*h**26)*26*h),(n,n,c*n)]:
    assert M-z**13*(N+h**26*M)==target
assert Q(13,156)<Q(8,10)
print("Both low terms and translated coefficient 26h checked")
critical()
Tmatrix()
assert [int(k) for k in (Mat([[8,11],[12,11]],13).inv()*Mat([[7],[9]],13)).entries()]==[7,5]
assert (7*8+11+5*7)%13==11 and (7*2+7)%13==8
for d,a,b,expected in [(3,4,3,1),(9,1,10,4)]:
    assert (a-d*b-12*(1-d*d))%13==0 and (2*(a-b)+1-d)%13==0
    hi,_,_=gate(cubic(a*x,x,b*x,d*x))
    residual=hi[2]-hi[0]*Q(12,8)
    assert all(not red(residual[k]) for k in range(4))
    assert red(residual[4])==expected
    print("omega", d, "weight 12", expected)
