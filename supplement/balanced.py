"""Common form for equal endpoints, with the squared half-length carrying weight 2.
Representation: P=(x^2-Z)^m (D^2+R) + g H_m, H_m'=(2m-1)(x^2-Z)^(m-1).
"""
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,ctx
from math import comb
from quartic28 import evaluate
from layer_audit import write
ctx.threads=1
def equation14():
    ring=fmpq_mpoly_ctx.get(('c','d','u','v','g'))
    c,d,u,v,g=ring.gens()
    one=ring.constant(1)
    M=[one,2*c,c**2+2*d,2*c*d+u,d**2+v]
    def h(i,m):
        return (-1)**(i//2)*comb(m,i//2) if i%2==0 and 0<=i<=2*m else 0
    P=[sum(q*h(i-j,14) for j,q in enumerate(M))+g*h(i-5,13)*27/(32-i) for i in range(26)]
    F=dict(zip([9,17,18,19,21,25],evaluate(P)))
    assert all(all((k-sum(i*j for i,j in enumerate(t,1)))%2==0 and
                   sum(i*j for i,j in enumerate(t,1))<=k for t in f.monoms()) for k,f in F.items())
    return F
if __name__=='__main__':
    F=equation14()
    S=F[9].context()
    c,d,u,v,g=S.gens()
    for k,f in F.items():
        print(k,len(f),f.subs({'u':0,'v':0,'g':0}))
    write(F,79,'tmp/bal14.txt')

