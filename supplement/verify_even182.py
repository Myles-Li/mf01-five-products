"""Check the even directions at characteristic 13, for the score 182."""
import frob_even
from frob_square import determinant,quad_lambda,quad_obst
from finite_even13 import at_U0,at_V0,v0_motion
from even_tail13 import gradient,tail,red,val
if not __debug__:raise RuntimeError('enable assertions')
def cut(M,C,J,sub,delta=True):
    N=[[sub(f)for f in row]for row in M]
    d=determinant(N)
    assert d
    if delta:
        for z in quad_lambda(N):
            g=[sum(t*sub(f) for t,f in zip(z,row))for row in C]
            d=d.gcd(determinant([list(map(sub,J)),g[:3],g[3:]]))
    return d
def affine():
    T,H,M,C,J=frob_even.calc()
    a,b,c,s=T.gens()
    h=H.compose(a,b,-1-a-b,s)
    u=a+3;v=b+2*a+3
    assert h==(a+3)*(a*a+10*a+2*b+2)*(a*a+11*a+9*b+10)*(a+7*b+8)**2
    assert H==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
    assert not (a*a+11*a+9*b+10)%(u*u-4*v)
    assert not (a+7*b+8)%v
    B=-(a*a+10*a+2)/2
    def sub(f):return f.compose(a,B,-1-a-B,s)
    assert sub(h.derivative(1))==2*(a+3)**7
    d=cut(M,C,J,sub)
    assert d==a*(a+3)**15
    print('regular affine component',d.factor(),flush=True)
    D,L=at_U0();v,=D.context().gens()
    assert D==10*v**8*(v+8)*(v*v+3*v+10)
    from itertools import combinations
    g=0*v
    for ids in combinations(range(5),3):
        g=g.gcd(determinant([[col[i] for i in ids] for col in L[:3]]))
    assert g==v**5
    print('U zero',D.factor(),flush=True)
def singular():
    da,dr,N,Y,q=at_V0()
    t,r=da.context().gens()
    assert da==-dr and da==11*(t+1)**4 and N==(t+1)**6 and Y==2*(t+1)**9
    A,B,C=v0_motion(True)
    t,b=A[0].context().gens()
    def sub(f):return f.subs({'b':-1})
    assert all(not sub(y+3*x) for x,y in zip(A,B))
    d=sub(determinant([A,C]))
    g=sub(determinant([A,B]).derivative(1))
    assert d==2*(t+3)*(t**4+8*t**3+4*t*t+10*t+8)*t*t*(t+1)**19
    assert g==2*(t+6)*(t*t+5*t+8)*(t+1)**26
    print('V zero',d.factor(),g.factor(),flush=True)
def infinite():
    T,R=tail();h,z=T.gens()
    assert R[7,6]==-26*(h+z/25)
    for i in (0,2,4,6):
        for j in range(7,30,2):
            f=R[j,i]
            assert all(sum(m)==j-i for m in f.monoms())
            r=h*0
            if j==i+13:r-=2*h**13
            if j==19:r-=2*z**13*(h+z)**(6-i)
            assert all(val(v)>=1 for v in (f-r).coeffs())
    for j,u,v in ((9,9,6),(11,1,1)):
        assert red(R[j,6](1,1)/169)==u
        assert val(R[j,6].derivative(0)(1,1))>=2
        assert red(R[j,4](1,1)/13)==v
    assert val(R[13,6](1,1))>=2
    T,H,L,J=gradient()
    a,b,c,s=T.gens();I=0*a+1
    for i,U in enumerate([(I,b,-(I+2*b)/7,s),(2+b,1+2*b,b,s)]):
        def sub(f):return f.compose(*U)
        assert not sub(H)
        R=I
        for nums in [(3,5,7,0,19),(3,5,7,9,1),(3,5,7,9,11)]:
            Y=[list(r)for r in zip(*(L[j]for j in nums))]
            d=cut(Y[:5],Y[5:],J,sub,not i)
            print('infinite',i,nums,d.factor(),flush=True)
            R*=d
        if i==0:assert R==(b+4)**15
        else:assert not (b**43*(b-1)**27*(b-2)*(b**3+2*b*b+5*b+12)*(b**3+4*b*b+3))%R
if __name__=='__main__':
    affine();singular();infinite()
