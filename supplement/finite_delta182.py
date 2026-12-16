"""First odd directions at finite even double-root points, using the next even layer."""
from frob_square import determinant, quad_obst, quad_lambda
from lastgate import forms
from flint import nmod_mpoly_ctx
from math import comb
if not __debug__:raise RuntimeError("enable assertions")

def Y(k,I):
    return [I*(comb(k,j//2)*(-1)**(k-j//2) if j%2==0 else 0) for j in range(2*k+1)]
def oddcols(t):
    T=t.context()
    u,s=T.gens();o=0*t;I=o+1
    N=[I,o,t-2,o,1-2*t,o,t]
    base=N+[o]*19+[-m for m in N[:-1]]
    F,L,j,e,q=forms(base)
    assert not any(list(F.values())+L+q+j[1:]+e[1:]) and j[0]==3*(t+1)**5 and e[0]==(t+1)**13
    def col(P):
        H=base[:]
        for i,m in enumerate(P):
            if i:H[32-i]+=s*m
        F,L,j,e,q=forms(H)
        B3=H[3]/4;B5=(H[5]-3*H[2]*B3)/4
        def d(f):return f.derivative(1).subs({'s':0})
        return [d(f)for k,f in F.items()if k!=18]+[d(f) for f in (L[3],j[1],e[1],j[2],e[2],B3,B5)]
    return j[0],e[0],list(map(col,[[o]+Y(14,I),[o]+Y(13,I),[o]*13+[I],[o]+Y(12,I),[o]*13+N[::-1],[o]+Y(11,I)]))
def test():
    T=nmod_mpoly_ctx.get(('t','s'),13);t,s=T.gens();o=0*t;I=o+1
    j,e,cols=oddcols(t)
    _,_,_,K,L,_=quad_obst(o,-I,t,I)
    V,W=[L[4][i]-2*(t+1)**3*L[0][i]for i in (0,2)]
    assert V==10*(t+1)**10 and W==11*(t-2)*(t+1)**10
    for i in (4,5):
        M=[list(row)for row in zip(*cols[:4],cols[i])]
        assert determinant([M[k][:3] for k in (0,1,2)])==10*(t+1)**9
        d=determinant(M[:5]);a=b=c=h=f=g=d
        for z in quad_lambda(M[:5]):
            l,j5,e5,j3,e3,b3,b5=[sum(x*y for x,y in zip(z,row))for row in M[5:]]
            a=a.gcd(l)
            b=b.gcd((j*e5-e*j5)*W-(j*e3-e*j3)*V)
            c=c.gcd((V*b5-W*b3)*V**2*e+(V*e3-W*e5)*(2*V*W-(t-2)/4*V**2))
            h=h.gcd(j*e5-e*j5).gcd(j*e3-e*j3)
            f=f.gcd(z[-1])
            g=g.gcd(z[3])
        if i==4:
            assert d==5*(t+3)*(t**4+8*t**3+4*t**2+10*t+8)*t*t*(t+1)**15
            assert a==t*t*(t+1)**15 and b==(t+1)**15 and f==(t+1)**15 and g==t*t*(t+1)**9
        else:
            assert d==10*(t+6)*(t*t+5*t+8)*(t+1)**21
            assert a==b==(t+1)**21 and f==(t+1)**15 and g==(t+1)**14
        print('directions',i,d.factor())
        print('L,Delta,sm,unit,last',*[p.factor()for p in (a,b,c,h,f)])
def motion():
    from finite_even13 import v0_motion
    A,B,C=v0_motion(True);t,b=A[0].context().gens()
    D=determinant([A,C]).subs({'b':-1})
    assert D%t**2==0 and (D//(t**2))(0,0)!=0
    assert all(not f%(t*t)for f in C)
    # Truncated odd input, modulo xY^13, xY^14, xY^15.
    T=nmod_mpoly_ctx.get(('y','t','s'),13);y,t,s=T.gens()
    N=(y+1+t)*(y+s)**2
    r=-2*y**12*N
    v=(-24*y**11-176*(y+1)*y**10)*N
    assert r%y**13==-2*(t+1)*s**2*y**12
    assert v.subs({'s':0})%y**13==6*(t+1)*y**12
    assert v.derivative(2).subs({'s':0})%y**12==-352*(t+1)*y**11
    print('odd motions and the double zero at t=0 checked')
if __name__=='__main__':
    test()
    motion()
