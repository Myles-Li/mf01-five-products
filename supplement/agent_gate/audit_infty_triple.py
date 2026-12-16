"""Independent audit of the two triples at infinity, order (13,13).
No imports of project formula code. Rational arithmetic and F_13 identities.
"""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError('assertions required')
from flint import fmpq_poly as R,fmpq as Q,nmod_poly as Poly,nmod_mat as Mat,nmod_mpoly_ctx as C,ctx
from math import comb
ctx.threads=1
x=R([0,1])
def red(q):return int(q.p)*pow(int(q.q),-1,13)%13
def convolution(a,b):
    return [sum((a[i]*b[k-i] for i in range(max(0,k-len(b)+1),min(len(a),k+1))),a[0]*0)
            for k in range(len(a)+len(b)-1)]
def tailcheck():
    # Set h=1, Z^2=1+x, so the descending quadratic is 1-2z-xz^2.
    one=x**0
    z=one*0
    A=[one]
    for n in range(13):
        if n==12:B=A
        A=convolution(A,[one,-2*one,-x])
    H=[z]*7+[13*B[i-7]/(32-i) for i in range(7,32)]
    H[19]-=(1+x)**6
    assert all(not red(v) for f in H for v in f.coeffs())
    T={}
    for i in range(7):
        # Compute the i-th column by polynomial division of y^(32-i).
        cols=[z]*32
        for j in range(i,7):
            m=(one if j==i else z)-cols[j]
            for l,v in enumerate(A):
                if j+l<32:cols[j+l]+=m*v
        assert cols[:7]==[one if k==i else z for k in range(7)]
        G=-25*cols[7]/13
        if i==6:assert G==50
        if i==4:assert red(G(0))==6
        assert all(int(v.q)%13 for v in G.coeffs())
        for j in range(8,32):
            q=(cols[j]+G*H[j]+2*(i+13==j)-(1-(1+x)**13)*(i+26==j))/13
            assert all(int(v.q)%13 for v in q.coeffs())
            assert 2*q.degree()<=j-i
            T[j,i]=q
    assert T[9,6]==16*(575-3*(1+x))/23
    A=[[red(T[j,6](0)/13),red(T[j,6][1]),red(T[j,4][0]),red(T[j,2][0])] for j in [9,11,13,15]]
    assert A==[[8,3,9,3],[9,2,3,6],[5,2,10,5],[8,12,4,3]]
    assert (9*(-3)+9*3)%13==0 and (-2*9+3*3)%13==4 and (-2*9+10*3)%13==12
    print("Tail for columns 0..6, rows 8..31, independent g and shifted H checked",A)

def gate(A):
    z=A[0]*0
    p=A+[z]*(32-len(A))
    assert not p[1]
    def fract(d,n):
        # Derivative of the descending data, not sequential square roots.
        y=[p[0]]
        for k in range(1,n+1):
            y.append(sum(((i*(d+1)-k*d)*p[i]*y[k-i] for i in range(1,k+1) if p[i]),z)/(d*k))
        return y
    # use rational lifts even for rows divisible by 13, for pure mod-13
    # multipolynomial calls replace the degree-13 recurrence by a square
    # coefficient equation if the denominator would vanish
    def sqrt(A,n):
        u=[A[0]]
        for i in range(1,n+1):
            u.append((A[i]-sum((u[k]*u[i-k] for k in range(1,i)),z))/2)
        return u
    if isinstance(z,R): S=fract(2,16)
    else:S=sqrt(p,16)
    B=fract(4,8)
    I=fract(-4,5)
    j=[a-b for a,b in zip(convolution(B,B),S)]
    g=[a-b for a,b in zip(convolution(S,S),p)]
    L=convolution(g[20:26],I)[:5]
    e=[g[20+i]-v for i,v in enumerate(convolution(L,B)[:12])]
    assert not any(e[:5])
    f=[g[17],g[19],L[1],e[5],L[3]-L[0]*p[3]/8]
    U=j[11]+j[10]*e[7]-10*j[9]
    rr=j[13]+2*j[11]+j[10]*(2*e[7]+e[9])-10*j[9]
    return f,[g[18],L[0],L[2],e[6]],(j[9],U,rr)
def cubic(a,b,c,d):
    I=a**0
    return convolution([I,-3*I,3+a,-1-a+b],[I,3*I,3+c,1+c-d])
def v(z):return [red(c[1]) for c in z]
def Tmatrix():
    y=x;Y=y*y-1
    def col(f):
        base=Y**3*y**26
        P=[base[32-i]+x*f[32-i] for i in range(32)]
        hi,ev,g=gate(P)
        return v(hi),v(ev),v(g)
    def m(i):return Y**16//(y-1)**i
    def n(i):return Y**16//(y+1)**i
    B={'m':m(9)+n(9),'n':m(10)-n(10),'H':y**13*Y**3,'J':y**13,
       'X':y**25,'V':y**23,'W':y**21,'U':y**19,'T':y**13*(Y**3-1)}
    cols={i:col(f)[0] for i,f in B.items()}
    def M(names):
        return Mat([cols[i] for i in names],13)
    A=M('mnHJ')
    inv=Mat([r[:4]for r in A.tolist()],13).inv()
    transformed={}

    for i in 'XVWUHTJ':
        w=Mat([cols[i][:4]],13)*inv
        transformed[i]=[int(c)for c in w.entries()]+[(int((w*A)[0,4])-cols[i][4])%13]
    assert [transformed[j] for j in 'XVWU']==[[1,8,8,8,2],[7,1,1,3,6],[3,0,7,5,2],[2,6,5,2,1]]
    for ids,kernel,values in [('XVHJ',[9,6,0,1],[12,2,2]),('XVWT',[5,12,11,1],[5,0,7]),('XVWU',[11,10,2,1],[11,9,6])]:
        mm=[transformed[i]for i in ids]
        assert Mat([r[:4]for r in mm],13).det()
        assert Mat([[r[0]-9*r[1],*r[2:]]for r in mm],13).det()
        assert Mat([r[1:4]for r in mm],13).rank()==3
        assert [int(v)for v in (Mat([kernel],13)*Mat(mm,13)).entries()]==[values[0],0,0,0,values[1]]
        assert sum(col(B[i])[2][-1]*j for i,j in zip(ids,kernel))%13==values[2]
    K=((1+Y)**13-1-Y**13)*Y**3/13
    Ce=col(K)[1]
    q9=col(2*(m(9)-n(9)))[1]
    q10=col(2*(m(10)+n(10)))[1]
    assert [(a+b)%13 for a,b in zip(Ce,q9)][:3]==[0,4,12]
    assert [(a+8*b)%13 for a,b in zip(q10,q9)][:3]==[0,6,1]
    assert q9[0]!=0
    assert int(M('mXVHJ').det())==8
    print("K rows, three singular kernels and projection columns verified",cols)
    return M('mXVHJ')

def audit12(A):
    # Use the complete polynomial lifted to Q. Track 13*z and z^4 terms
    # independently. The full input column of Y^26 N is not reduced first.
    dual=A.inv()*Mat([[0],[0],[0],[1],[1]],13)
    assert list(map(int,dual.entries()))==[4,12,12,2,6]
    for b in (3,9):
        c=12*(1+b)
        q=cubic(c*x,x,c*x,b*x)
        f,e,_=gate(q)
        assert all(red(k[j])==0 for k in f for j in range(4))
        C=[(red(g[4])+9*red(g[1]/13))%13 for g in f]
        assert C=={3:[3,0,11,7,4],9:[12,0,5,2,3]}[b],C
        result=[int(v) for v in (-Mat([C],13)*A.inv()).entries()]
        assert result=={3:[0,5,1,8,5],9:[0,7,4,6,7]}[b]
        assert (Mat([C],13)*dual)[0,0]==0
        assert result[-1] and result[-2] and result[-3] and (result[-1]+result[-2])%13==0
        print("weight 12, lambda",b,"C",C,"m9 X V H J",result)
def omega(A):
    T=C.get(('s','i','k'),13)
    s,i,k=T.gens()
    q=cubic(11*s,s*(1+i),11*s,s)
    obs=[5,2,2,9,1]
    assert not any((A*Mat([[v]for v in obs],13))[j,0] for j in (0,1,2))
    def coeff(p):
        return sum(u*v for u,v in zip(gate(p)[0],obs))
    def linear(p):
        return p.derivative(1).subs({'i':0})
    p=q+[s*0]*25
    H=5*s**3*i
    for j,n in [(7,5),(9,12),(11,11),(13,-6*k*s),(19,q[6]+2*k*s)]:p[j]+=n*H
    for j in range(7):p[j+13]+=q[j]*H
    def low4(f):
        return T.from_dict({m:v for m,v in linear(f).to_dict().items() if m[0]<=4})
    assert low4(coeff(q))==7*s**4
    assert low4(coeff(p))==(3*k+4)*s**4
    y=coeff(cubic(11*x,2*x,11*x,x))
    assert red(y[1]/13)==7
    assert (-2*pow(3,-1,13))**3%13==5
    print("Omega: 7, 3k+4, 13*7; final cube",(-2*pow(3,-1,13))**3%13)

def critical():
    T=C.get(('t','a','b','c','d'),13)
    t,a,b,c,d=T.gens()
    n=cubic(t*t*a,t**3*b,t*t*c,t**3*d)
    F,U,R0=gate(n)[-1]
    def cut(g,k):
        return T.from_dict({m:v for m,v in g.to_dict().items()if m[0]<=k})
    F6=3*(a**3+2*b*b-c**3-2*d*d)
    F5=a*b-c*d
    R8=a**4+9*a**3*c+6*a*b*b+9*a*b*d+4*a*c**3+8*a*d*d+5*b*b*c+4*b*c*d-c**4+7*c*d*d
    assert cut(F,6)==6*F5*t**5+t**6*F6
    assert cut(U,6)==t**6*F6
    assert cut(R0,8)==-(a+c)*F5*t**7+R8*t**8
    R8c=R8.compose(t,c*d,t**0,c,d)
    A0=F6.compose(t,c*d,t**0,c,d)
    B0=(b*(a**3-3*b*b)-d*(c**3-3*d*d)).compose(t,c*d,t**0,c,d)
    def row(g,h):
        v=g//h
        assert h*v==g
        lo=v.subs({'c':0})
        hi=(v-lo)//c**3
        assert hi*c**3+lo==v
        return hi,lo
    s,u=row(A0,3*(d-1))
    p,q=row(B0,d-1)
    j,k=row(R8c,c*(d-1))
    assert (s*q-u*p).gcd(s*k-u*j).is_constant()
    for w,goal in [(3,3),(9,12)]:
        coef=(R8.subs({'b':0,'d':0})-(a+c)*F5).subs({'a':1,'b':4,'c':w,'d':4*w*w%13})
        assert coef==goal
    # Change variables c->i,d->u, then A_+=a+i, B_+=b+i*u
    F1,U1,R1=[z.compose(t,a+c,b+c*d,a,b) for z in (F,U,R0)]
    V=R1-4*a*t*t*F1-10*a*t*t*U1
    assert not cut(V,6)
    V0=V.derivative(3).subs({'c':0})
    assert cut(V0,9)==10*b*(a*d+b)*t**8+(3*a**3*d+5*a*a*b+7*b*b*d)*t**9
    print("F U R through weight 8, coprime minors, V through weight 9 checked")
if __name__=='__main__':
    tailcheck()
    A=Tmatrix()
    critical()
    audit12(A)
    omega(A)
