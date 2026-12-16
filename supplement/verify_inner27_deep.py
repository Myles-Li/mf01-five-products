"""The secondary scale near x^2(x^2+x+b)^2 at infinity for contact sum 27."""
from flint import nmod_poly as P,nmod
from math import comb
from verify_square27_unit import coeff,red
from frob_square import nmod_mpoly_ctx,quad_obst,determinant

if not __debug__:raise RuntimeError("enable assertions")


x=P([0,1],13)
U=x*x+1
S=U**7
W=sum(comb(13,i)//13*x**(2*i) for i in range(1,13))
C=W*U
def info(p):
    return [int((p%S)[i]) for i in range(13,6,-1)]


def base():
    cols=[C,x**13*U,-x**25,-x**24,-x**23,x**13]
    assert [info(p)for p in cols]==[
        [0,5,0,7,0,3,0],[7,0,5,0,4,0,4],[12,0,6,0,5,0,4],
        [0,12,0,6,0,5,0],[7,0,9,0,10,0,3],[1,0,0,0,0,0,0]]
    assert (7*6+5)%13==8
    A=x**7
    for j in range(6,-1,-1):
        A+=int((S-A*A)[7+j])*x**j/2
    F=(C-5*x**24)%S
    l=F//A
    assert int((A*A-S)[6])==9 and int(((l*l)%A)[6])==4
    print('residue columns and two inner projections checked')


def lower():
    factor=((C%x**26)-5*x**24)//S
    Cr=((x*U**13+x*W)%x**26)-7*x*U**6*factor
    Cd=(2*x*C)%x**26-x*S*factor
    def obs(p):
        a,_,b=info(p)[:3]
        return (6*a+b)%13
    assert [obs(p)for p in [Cr,Cd,-x**23]]==[8,9,12]
    for a in (10,11):
        f=[coeff(a,i)for i in range(3)]
        m=lambda i,j:nmod(red(f[i][j]),13)
        n=-m(2,25)/m(1,25)
        t=m(1,24)*n+m(2,24)
        c=5*(m(1,23)*n+m(2,23))/t
        u=n*obs(Cr)+c*obs(-x**23)
        assert (n,t,c,u)=={10:(1,7,11,10),11:(6,4,0,9)}[a]
        for b,l in [(6,10),(10,6)]:
            den=6/nmod(b,13)-11*l
            assert den
            r=-u/den
            if b==10:
                assert r=={10:12,11:3}[a]
                d=r/b
                assert (4*n*r-(2*b-3)*d*d-2*n*d)=={10:5,11:2}[a]
    print('first variation at orders 4 and 5 checked')


def upper():
    p=9*x**13*U-12*x**25+x**13
    V=(9*x**13*(8*x+16*x*U)-(7*8*x*U**6+8*x*S)*(p//S))%x**26
    assert info(p)==[0,0,0,0,5,0,6]
    assert info(V)==[0,12,0,2,0,10,0]
    assert info(V+8*C)==[0,0,0,6,0,8,0]
    print('first variation at orders 13 and 14 checked')


def outer(b):
    T=nmod_mpoly_ctx.get(('q',),13)
    q,=T.gens();o=q*0;I=o+1
    f,j,E,S,M,pr,last=quad_obst(I,b*I,o,I,'direct')
    Q=[pr([o]*i+[I])for i in (12,11)]
    Y=pr([o]*9+[I,q])
    h=[v[0][3:] for v in Q+[Y]]
    y=h[0][0]*h[1][1]-h[1][0]*h[0][1]
    a=(h[1][0]*h[2][1]-h[2][0]*h[1][1])/y
    c=(h[2][0]*h[0][1]-h[0][0]*h[2][1])/y
    def mix(i):
        return [a*w+c*z+k for w,z,k in zip(Q[0][i],Q[1][i],Y[i])]
    L=mix(1);e=mix(2);l=last(L)
    Nv=[I,2*I,2*b*I-(2*b+1)*I/4]
    assert c==({6:10,10:6}[b]*q+{6:11,10:1}[b])
    if b==6:
        assert j==[I,2*I,8*I]
        assert determinant([j,Nv,l])==2*q*q+9*q+8
        assert int(determinant([j,e,l])[3,])==4
        assert determinant([j,Nv,l])(1)==6
    else:
        assert l==[4*q*q+3*q+4,8*q+10,12*I]
        assert determinant([[I,o,o],Nv,l])(11)==2
    print('outer rows at b =',b,'checked')


if __name__=='__main__':
    base()
    lower()
    upper()
    outer(6)
    outer(10)

