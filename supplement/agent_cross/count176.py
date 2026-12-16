"""Score 176, characteristic 13: three discarded surfaces and one double point."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from fractions import Fraction
from math import prod
from flint import nmod_poly,nmod_mat,nmod_mpoly_ctx
from verify_ordinary27_zero import data_gen
if not __debug__:raise RuntimeError('enable assertions')

def sqrt_floor(P):
    x=nmod_poly([0,1],13)
    m=P.degree()//2
    H=x**m
    for i in reversed(range(m)):
        H+=7*(P-H*H)[i+m]*x**i
    assert (P-H*H).degree()<m
    return H

def surface_matrices():
    x=nmod_poly([0,1],13)
    D=x*x+x+1
    assert D(0) and D(1) and D.gcd(x*x+1)==1
    def col(S,f):
        b=sqrt_floor(S)[7]
        u=f%S
        return [int(u[15]),int(u[14]),int(u[13]),int(u[11]-3*b*u[12]/2)]
    Y=x-1
    A=x**6*Y**8
    S=A*D
    T=[Y**26-1,A,x*A,S**2//x**7]
    V=nmod_mat([col(S,f)for f in T],13)
    assert V.tolist()==[[9,10,11,12],[0,1,5,0],[1,5,2,10],[1,6,8,9]]
    assert V.det()==12
    print('Finite square, columns transposed:',V.tolist(), 'det',V.det())
    N=(x*x+1)*D**2
    S=(x*x+1)**7*D
    assert S*S-x**26*N==N and N[1]==2
    V=nmod_mat([col(S,f) for f in (x**26,x**27,x**13*N,x**25)],13)
    assert V.tolist()==[[0,1,0,11],[1,0,7,8],[2,10,2,2],[0,0,1,7]]
    assert V.det()==12
    print('Quadratic times square, columns transposed:',V.tolist(),'det',V.det())

def infinity_square():
    # By homogeneous scaling set the nonzero cubic constant equal to 1.
    R=nmod_mpoly_ctx.get(('A','B','z'),13)
    A,B,z=R.gens()
    zero=0*z
    one=z**0
    def conv(X,Y,n):
        return sum((x*Y[n-i] for i,x in enumerate(X)if 0<=n-i<len(Y)),zero)
    D=[one,B,A,one]
    D2=[conv(D,D,k)for k in range(7)]
    # Solve N and V directly by successive corrections, using the first three high rows.
    def trunc(p):
        return R.from_dict({t:int(v)for t,v in p.to_dict().items()if t[2]<=16})
    v=z**13
    V=[zero]*13
    N=D2[:]
    for _ in range(18):
        q=[zero]*6
        q[5]=one
        for i in range(5,0,-1):
            q[i-1]=N[i]+3*z*q[i]-(3*z**2*q[i+1]if i+1<=5 else 0)+(z**3*q[i+2]if i+2<=5 else 0)
        g=N[0]+3*z*q[0]-3*z**2*q[1]+z**3*q[2]
        h1=z*z*(3*q[0]-z*q[1])
        h2=-z**3*q[0]
        U=[]
        for k in range(13):
            rhs=(h1 if k==12 else h2 if k==11 else zero)-v*((N[k] if k<=6 else zero)+(g if k==0 else zero))
            U.append(trunc((rhs-conv(V,V,13+k))/2-conv(D,U,k)))
        N=[trunc(D2[k]+2*conv(D,V,13+k)) for k in range(7)]
        if U==V:break
        V=U
    else:raise RuntimeError('insufficient precision')
    S=V+D
    P=[zero]*33
    for i,x in enumerate(N):
        P[26+i]+=x
        P[13+i]-=v*x
    P[25]+=h1
    P[24]+=h2
    P[13]-=v*g
    P[12]-=v*h1
    P[11]-=v*h2
    G=[trunc(conv(S,S,i)-P[i])for i in range(33)]
    assert not any(G[13:])
    assert G[11]==0 and G[12]==6*B*B*z**16
    assert G[11]-3*A*G[12]/4==2*A*B**2*z**16
    print('Cubic square: G_12, G_11, F_21 mod z^17 =',G[12],G[11],G[11]-3*A*G[12]/4)

def double_point():
    context,F,L,J,E,q,P=data_gen(2)
    p=[1,1,10,12,9,7,8]
    assert not any(int(f(*p))for f in F.values())
    M=nmod_mat([[int(f.derivative(i)(*p))for i in range(1,7)]for f in F.values()],13)
    v,n=M.nullspace()
    w,m=M.transpose().nullspace()
    assert n==m==1
    assert list(F)==[9,17,18,19,21,25]
    v=nmod_mat([[i] for i in (9,4,3,3,4,1)],13)
    w=nmod_mat([[i] for i in (4,5,5,1,4,1)],13)
    assert (M*v).rank()==(M.transpose()*w).rank()==0
    D2=sum(int(w[k,0])*int(v[i,0])*int(v[j,0])*int(f.derivative(i+1).derivative(j+1)(*p))
           for k,f in enumerate(F.values())for i in range(6)for j in range(6))%13
    assert D2==10
    C=nmod_mat([[int(x(*p))for x in arr]for arr in [J,E,q]],13)
    assert C.tolist()==[[0,4,2],[2,1,0],[6,7,4]]
    assert C.det()==10
    x=nmod_poly([0,1],13)
    poly=x**11*(x-1)**16*nmod_poly([7,9,12,10,1,1],13)+8*(x**26-2*x**13)
    root=sqrt_floor(poly)
    base=sqrt_floor(root)
    delta=root**2-poly
    err=base**2-root
    quo=delta//base
    quo=quo-quo[0]
    rem=delta-base*quo
    assert delta.degree()<=12 and err.degree()<=6 and 2*quo[3]==base[7]*quo[4] and rem[7]==base[7]*rem[8]
    def project(f):
        h=f-f[8]*base
        return [int(h[6]),int(h[5]),int(h[3]-base[7]*h[4]/2)]
    assert [project(f) for f in (err,rem,quo**2)]==C.tolist()
    print('Double point, rank',M.rank(),'left-right Hessian',D2,'last determinant',C.det())

def count():
    cover=prod([1,2,3,4,5,6])
    full=prod([17,18,19,21])
    removed=cover*(Fraction(7,2)+Fraction(16,6)+Fraction(26,4))
    rem=(full-removed)*9*25/cover
    assert (full,removed,rem)==(122094,9120,Fraction(282435,8))
    print('Initial surface degree',full,'removed degree',removed,'remaining bound',rem)
    print('At most',int(rem)-1,'distinct high-row points, at most',int(rem)-2,'after the known point.')

if __name__=='__main__':
    surface_matrices()
    infinity_square()
    double_point()
    count()
