"""Check the weighted motion at x^6+x^2 and the two conic tests."""
from ap_motion13 import jets
from even_tail13 import tail, red, val
from verify_tail182 import odd,determinant
from flint import nmod_mpoly_ctx, fmpq_mpoly_ctx, fmpq, fmpq_mat
from lastgate import forms
if not __debug__:raise RuntimeError("enable assertions")
def exact():
    T=fmpq_mpoly_ctx.get(('t','c','p','e','r','s','v'))
    t,c,p,e,r,s,v=T.gens()
    # An auxiliary coefficient can be a polynomial in the other variables.
    # Parameter powers of t are weights; take the precise terms needed.
    base=[1+0*t,0*t,8*c*t**2/7,p*t**3,1+0*t,c*p*t**5,c*t**2,7*p*t**3/8,e*t**4,3*c*p*t**5/4,r*t**6,s*t**7,0*t,v*t**9]+[0*t]*18
    def cut(f,n):
        return T.from_dict({m:q for m,q in f.to_dict().items() if m[0]<=n})
    def high(P,n):
        def prod(X,Y,k):return cut(sum((X[j]*Y[k-j]for j in range(max(0,k+1-len(Y)),min(k+1,len(X)))),0*t),n)
        def root(X,d):
            A=[X[0]]
            for i in range(1,d+1):A.append((X[i]-prod(A,A,i))/2)
            return A
        S=root(P,16);B=root(S,8)
        J=prod(B,B,9)-S[9]
        G=[prod(S,S,i)-P[i] for i in range(26)]
        L=[]
        for i in range(4):L.append(G[20+i]-prod(L,B,i))
        assert not B[1]
        return G[18],G[19],J,G[17],L[1],G[25]-prod(L,B,5)
    A=high(base,6)[0]
    assert not cut(A,5)
    base[2]+=A*128/35
    e18,e19,*V=high(base,9)
    assert not cut(e18,9) and not cut(e19,6)
    assert not any(cut(f,8)for f in V)
    assert not (-3*V[0]/8-V[1]+2*V[2]+8*V[3])
    # The matrix entries are checked again directly against untruncated forms.
    T=fmpq_mpoly_ctx.get(('t','c'));t,c=T.gens();o=0*t;I=o+1
    P=[I,o,8*c/7,o,I,o,c]+[o]*25
    def column(v,i=0):
        Q=P[:]
        for j in v:Q[j]+=t
        F=forms(Q)[0]
        return [F[k][1,i] for k in (9,17,21,25)]
    M=fmpq_mat([column([5]),column([9]),column([13,17]),column([3],1)]).transpose()
    assert val(M.det())==0
    assert [M.inv()[2,i]for i in range(4)]==[fmpq(-3,8),-1,2,8]
    F=forms([I,o,t,o,I]+[o]*27)[0]
    assert F[18][1,0]==fmpq(-35,128)
    print('exact cancellations through weight 9 checked')
def coeffs():
    rows,cols=jets()
    assert [[red(x/13)for x in rows[0]]]+[list(map(red,v))for v in rows[1:]]==[[5,10,2],[11,9,7],[11,9,7]]
    assert all(not b for b,u,w in cols)
    assert [list(map(red,u))for b,u,w in cols]==[[12,6,6,7],[8,5,6,12],[7,11,12,6]]
    assert [list(map(red,w))for b,u,w in cols]==[[5,8,7],[1,5,2],[6,0,9]]
    T,L,J=odd();a,b,c,s=T.gens()
    def sub(f):return f.compose(a,1+0*a,-(a**3+2*a)/7,s)
    assert not sub(J[0])and sub(J[1])==9*a**13 and not sub(J[2])
    def det(k):
        m=[[sub(y) for y in L[j]]for j in (3,5,9,k)]
        return determinant([[row[i]for i in (0,1,3,4)]for row in m])
    for j,n,y in [(0,1,7),(7,6,1),(11,4,8),(13,3,5),(15,2,3),(17,1,7)]:
        v=det(j)
        assert not v%a**n and v[n,0,0,0]==y
    assert (3**5+5*8*3**3)%13
    print('three conic rows, last odd constraint and weight 13 checked')
def tails():
    T,R=tail();h,z=T.gens()
    U=nmod_mpoly_ctx.get(('x','c','w'),13);x,c,w=U.gens()
    def row(j,i):
        f=(R[j,i]+(2*h**13 if j==13+i else 0)+(2*z**13*(h+z)**(6-i) if j==19 else 0)
           -(h**26-z**26 if j==26+i else 0))/13
        assert all(val(q)>=0 for q in f.coeffs())
        return f
    for i in range(7):
        for j in range(7,30):row(j,i)
    def cv(j,i):return sum((red(v)*x**k[0]for k,v in row(j,i).to_dict().items()),0*x)
    V={j:cv(j,4)+c*cv(j,6) for j in range(7,14)}
    P=V[9]+c*V[7]
    a=c**3*V[7];b=c*V[11];d=V[13]
    Q=12*a+8*b+7*d
    E=c**3+10*(c*V[8]+V[10])
    assert P.subs({'x':0})==2*(c+1)*(c-4)
    assert E==(x*x+7*x+c+1)*(x*x+c+1)**2
    assert E(0,4,0)==8 and Q(0,4,0)==6
    C=0*x-1
    for k in (1,2,3):C-=P.compose(x,C,w)[k,0,0]*x**k/P.derivative(1)(0,-1,0)
    assert C==-1-2*x-x*x+5*x**3
    assert (a+5*b+6*d).compose(x,C,w)%x**4==6*x**3
    assert (a+7*b+8*d).compose(x,C,w)%x**4==12*x**3
    assert row(7,6)==-2*(h+z/25)
    assert [red(row(j,6)(1,1)/13)for j in (9,11)]==[9,1]
    assert [red(row(j,4)(1,1))for j in (9,11)]==[6,1]
    assert all(val(row(j,6).derivative(0)(1,1))>=1 for j in (9,11))
    assert all(val(row(j,6)(1,1))>=1 for j in (9,11,13))
    print('tail projections and third-order branch checked')
def conics():
    U=nmod_mpoly_ctx.get(('a','b','d','w'),13);a,b,d,w=U.gens()
    def form(j,e,q):return 4*w*w*j-4*w*e+q
    X=form(6*a+5*b+11*d,6*a+6*b+12*d,7*a+12*b+6*d)
    Y=form(5*a+b+6*d,8*a+5*b,7*a+2*b+9*d)
    assert X.resultant(Y,3)==12*(a+5*b+6*d)**2*(a+7*b+8*d)**2
    assert form(5,10,2)==7*(w+5)*(w+6)
    assert X.subs({'w':-6})==a+5*b+6*d and X.subs({'w':-5})==-a-5*b-6*d
    assert form(8,4,2)==6*(w-10)**2
    print('odd resultant checked')
def replay():
    # Direct cofactor elimination on the characteristic-13 even curve.
    from verify_tail182 import odd,determinant
    T,L,J=odd()
    a,b,c,s=T.gens();I=0*a+1
    def sub(f):return f.compose(a,I,-(a**3+2*a)/7,s)
    rows={7:[12,8,12,6,6,7,5,8,7],11:[0,10,8,5,6,12,1,5,2],13:[0,1,7,11,12,6,6,0,9],15:[0,8,0,0,0,0,0,0,0],17:[0,12,0,0,0,0,0,0,0]}
    for k in rows:
     Z=[list(map(sub,L[i])) for i in (3,5,9,0,k)]
     M=[[u[i]for u in Z]for i in (0,1,3,4)]
     v=[(-1)**i*determinant([r[:i]+r[i+1:]for r in M])for i in range(5)]
     S=[sum(x*t for x,t in zip(row,v))for row in zip(*Z)]
     for i,g in enumerate(S[:11]):
      if i in (0,1,3,4):assert not g
     def lead(f,n):
      e=n+1
      if e<0:return 0
      assert not f%a**e
      return int(f[e,0,0,0])*pow(3,n,13)*pow(int(v[4][1,0,0,0]),-1,13)%13
     def vec(f,h):return lead(f,(h-k+4)//2)
     assert [vec(v[2],5),vec(v[3],13),vec(S[2],7)]+[vec(f,7)for f in S[5:8]]+[vec(f,9)for f in S[8:11]]==rows[k]
    print("second computation of odd rows checked")
if __name__=='__main__':
    exact();coeffs();tails();conics();replay()

