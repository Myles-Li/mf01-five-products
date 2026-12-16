"""Residual obstructions at infinity at 13. Run after verify_even182.py."""
from even_tail13 import tail, red, val, gradient
from frob_square import determinant, quad_lambda
from lastgate import forms
from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx
from functools import lru_cache
from math import comb
if not __debug__: raise RuntimeError("enable assertions")

def lift_even():
    T=fmpq_mpoly_ctx.get(('r','s'))
    r,s=T.gens();o=0*r;I=o+1
    P=[I,o,r+2,o,2*r+1,o,r+s]+[o]*25
    F,X,*_=forms(P)
    R=nmod_mpoly_ctx.get(('r',),13)
    def reduce(f):
        return R.from_dict({(m[0],):red(c) for m,c in f.to_dict().items()})
    H=[F[18],X[0],X[2]]
    J=[reduce(f.derivative(1).subs({'s':0})) for f in H]
    K=[reduce(f.subs({'s':0})/13) for f in H]
    r,=R.gens()
    assert J[0]==12*(r-1)**6
    D=[J[0]*K[i]-J[i]*K[0] for i in (1,2)]
    V=10*(r*r+3*r+6);W=11*(r+8)*(r*r+10*r+10)
    assert D==[x*r**8*(r-1)**6 for x in (V,W)] and V.gcd(W)==1
    print("even lift transversal checked")
    return V,W

@lru_cache(None)
def odd():
    T,H,L,J=gradient()
    a,b,c,s=T.gens();o=0*a
    for i in L:
        base=[o+1,o,a,o,b,o,c]+[o]*25
        P=base[:]
        if i<2:
            for k in range(7): P[13+k]+=s*base[k]
            if i: P[19]+=s*c
        else: P[i]+=s
        F,X,j,e,q=forms(P)
        B2=P[2]/4
        B3=P[3]/4
        B5=(P[5]-12*B2*B3)/4
        def df(f):return f.derivative(3).subs({'s':0})
        assert L[i]==[df(f)for k,f in F.items()if k!=18]+[df(f)for k in (1,2)for f in (j[k],e[k],q[k])]
        L[i].extend(map(df,(X[3],B3,B5)))
    return T,L,J

def family():
    V,W=lift_even()
    T,L,J=odd();a,b,c,s=T.gens();R=V.context();r,=R.gens()
    def sub(f):return f.compose(2+r,1+2*r,r,0*r)
    j,e,q=map(sub,J)
    assert j==3*(r-1)**5 and e==r**13 and not q
    for nums in [(3,5,7,0,19),(3,5,7,9,1),(3,5,7,9,11)]:
        M=[[sub(f)for f in row]for row in zip(*(L[k]for k in nums))]
        d=determinant(M[:5]);p=h=g=d
        for z in quad_lambda(M[:5]):
            u=[sum(f*t for f,t in zip(row,z))for row in M[5:]]
            p=p.gcd(z[2]);h=h.gcd(u[6])
            g=g.gcd((j*u[1]-e*u[0])*W-(j*u[4]-e*u[3])*V)
        for f in (p,h,g):
            assert f and not (r**20*(r-1)**10)%f
        print(nums,"gcds",p.factor(),h.factor(),g.factor())

def six(x,nums):
    T,L,J=odd()
    def sub(f):return int(f(*x,0))
    M=[[sub(f)for f in row]for row in zip(*(L[k]for k in nums))]
    z=[(-1)**k*determinant([r[:k]+r[k+1:]for r in M[:5]])%13 for k in range(6)]
    assert any(z) and all(sum(c*t for c,t in zip(z,row))%13==0 for row in M[:5])
    u=[sum(f*t for f,t in zip(row,z))%13 for row in M[5:]]
    j,e,q=map(sub,J)
    d=determinant([[j,e,q],u[:3],u[3:6]])%13
    return z,u,d

def exceptions():
    T,R=tail();h,z=T.gens()
    def X(j,i):
        f=R[j,i]
        if j==i+13:f+=2*h**13
        if j==19:f+=2*z**13*(z+h)**(6-i)
        f=f/13
        assert all(val(c)>=0 for c in f.coeffs())
        return f
    B=[[red(X(j,i)(1,1)/(13 if i==6 else 1))for i in (6,4,2)]for j in (9,11,13)]
    assert B==[[9,6,12],[1,1,12],[10,8,11]] and determinant(B)%13==8
    assert val(X(13,6).derivative(0)(1,1))>=1
    assert val(X(15,6)(1,1))>=1
    t,=nmod_mpoly_ctx.get(('x',),13).gens()
    A=[[sum(red(c)*t**m[0] for m,c in X(j,i).to_dict().items()) for i in (6,4)] for j in (7,9,11)]
    d,g=(determinant([A[0],A[i]])for i in (1,2))
    assert d.gcd(g)==t*t*(t-1) and d.total_degree()==6
    assert A[0][1](1)==1
    for j in range(9,30,2):
        if j==19:continue
        for i in (0,2,4):
            W=X(7,6)*X(j,i)-X(7,i)*X(j,6)
            assert all(m[0]>=2 and val(c)>=0 for m,c in W.to_dict().items())
            if j==9 and i==4:assert red(W[2,4])==1
    for x,sets in [((1,6,0),[(9,11,0),(9,11,19),(9,0,19)]),
                   ((1,0,11),[(9,11,1),(9,11,13)]),
                   ((8,0,6),[(9,11,1),(9,11,13)])]:
        for extra in sets:
            nums=(3,5,7)+extra
            z,u,d=six(x,nums)
            print(x,nums,"kernel",z,"delta",d)
            if x[0]!=8:assert d
            else:
                j,e=2,6
                assert [int(f(*x,0))for f in odd()[2]]==[j,e,0]
                V,W=2,9
                assert (10*(36+18+6)-V)%13==0 and (11*14*106-W)%13==0
                assert ((j*u[1]-e*u[0])*W-(j*u[4]-e*u[3])*V)%13
                if extra[-1]==13:assert u[6]
                else:
                    small=(V*u[8]-W*u[7])*V**2*e+(V*u[4]-W*u[1])*(2*V*W-2*V**2)
                    assert small%13==10
                    print("small-root condition",small%13)
    T,L,J=odd()
    for x in ((1,6,0),(1,0,11),(8,0,6)):
        for ids in ((3,5,7,0,19),(3,5,7,9,1),(3,5,7,9,11)):
            assert determinant([[int(f(*x,0))for f in L[k][:5]] for k in ids])%13

if __name__=="__main__":
    family()
    exceptions()

