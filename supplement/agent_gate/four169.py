"""Quartic zero at infinity in the balanced 169 chart."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.infinite169 import gradient,tail,red
from agent_gate.double169 import even_pair
from agent_gate.finite169 import det,minors,gcd_all
from flint import nmod_mpoly_ctx,nmod_mat
if not __debug__:
    raise RuntimeError("enable assertions")
def check():
    (a,b,c,v),L,C,F=gradient()
    assert [int(f(1,0,0,0))for f in C]==[3,1,0]
    assert int(F.derivative(2)(1,0,0,0))==12
    assert tuple(int(f(1,0,0,0))for f in even_pair(a**0,0*a,True))==(10,11,10)
    def matrix(ns):
        return [[int(f(1,0,0,0))for f in row]for row in zip(*(L[i]for i in ns))]
    assert nmod_mat(matrix((3,5,7,0,19))[:5],13).det()
    for tailkeys in ((13,15),(13,0),(13,19),(0,19)):
        M=matrix((3,5,7,9,11)+tailkeys)
        A=M[:5]+[[x-3*y for x,y in zip(M[i],M[i+1])]for i in (5,8)]
        B=M[:5]+[M[11],[3*(3*u-2*v)-(4-10*3)*(2*x-3*y) for u,v,x,y in zip(M[13],M[12],M[6],M[9])]]
        d,e=[int(nmod_mat(N,13).det())for N in (A,B)]
        assert d*e
        print(tailkeys,d,e)
    Q,G=tail(True)
    T=nmod_mpoly_ctx.get(('H','Z'),13)
    H,Z=T.gens()
    V={}
    for (j,i),f in Q.items():
        V[j,i]=T.from_dict({((m[0]-1)//2,m[1]//2):red(x)for m,x in f.to_dict().items()})
    R=[[V[j,i]for i in (6,4,2)]for j in (9,11,13,15)]
    assert gcd_all(minors(R))==H**3*(H-Z)
    assert gcd_all(minors([row[:2]for row in R[:3]]))==H*(H-Z)
    # Exact numerator orders for h/Z small, preserving the rational coefficients.
    for i in (4,2,0):
        for j in list(range(11,32,2))+[0]:
            f=lambda k,i:Q[k,i] if k else G[i]
            d=det([[f(k,u)for u in (6,i)]for k in (9,j)])
            assert not d or min(m[0]for m in d.monoms())>=4
            if (j,i)==(11,4):
                assert any(m[0]==4 and red(v)for m,v in d.to_dict().items())
            if j!=11 and i!=4:
                e=det([[f(k,u)for u in (6,4,i)] for k in (9,11,j)])
                assert not e or min(m[0] for m in e.monoms())>=9
                if j in (0,13) and i==2:
                    assert any(m[0]==9 and red(v) for m,v in e.to_dict().items())
    # The first derivative of 4q6-q4^2 after eliminating rows 9 and 11.
    assert all(not (V[9,6]*V[11,i]-V[11,6]*V[9,i])%H for i in (2,4))
    D=lambda i:(V[9,6]*V[11,i]-V[11,6]*V[9,i])//H
    f=(4*(V[9,4]*D(2)-V[9,2]*D(4))*D(4)-D(2)**2*V[9,6]).subs({'Z':1})
    assert not f(0,0) and int(f.derivative(0)(0,0))==4
    assert int(V[9,6](0,1))==3 and int(D(4)(0,1))==4 and int(D(2)(0,1))==8
    print("All divisibilities and small h/Z check pass.")
if __name__=='__main__':
    check()
