"""Independent audit of SQUARE169_OUTER and SQUARE169_COMB.
Uses a parity ring with formal s=rho^2, and direct binomial expressions.
No imports from the proof or any other MF-01 module.
"""
from math import comb
from flint import fmpq_mpoly_ctx as Rat,nmod_mpoly_ctx as Mod,nmod_mat,ctx
if not __debug__:raise RuntimeError('assertions required')
ctx.threads=1

def gate():
    # Every odd descending coefficient is divided by rho^3.
    # A product of two such odd terms therefore has an extra factor s^3.
    R=Rat.get(('s','a','b','c','d','e','f','g','i','j','k','l','m','n','o','h'))
    s,a,b,c,d,e,f,g,i,j,k,l,m,n,o,h=R.gens()
    I=a**0;O=0*a
    def sf(P,u):
        return R.from_dict({(0,)+q[1:]:v for q,v in P.to_dict().items() if q[0]==u})
    def cut(P):
        return sum((sf(P,r)*s**r for r in range(3)),O)
    def root(A):
        b2=I/2
        b3=A/2
        b4=(s*b-b2*b2)/2
        b5=c/2-b2*b3
        b6=cut(s*s*d/2-b2*b4-s**3*b3*b3/2)
        b7=cut(s*e/2-b2*b5-b3*b4)
        b8=cut(s**3*f/2-b2*b6-s**3*b3*b5-b4*b4/2)
        J7=cut(2*(b2*b7+b3*b6+b4*b5)-s*s*g)
        yield J7
        ll=s*j-b2*i
        t=2*(s*l-i*b5-ll*b3)
        # G9=rho^3*(t+i*b3); this is exact, not a lowest-order substitution.
        E8=s*s*k-i*b4-ll*b2
        J6=2*(b2*b8+b4*b6)+s**3*(2*b3*b7+b5*b5)
        J5=2*(b3*b8+b4*b7+b5*b6)
        J3=2*(b5*b8+b6*b7)
        E6=s**3*m-i*b6-ll*b4-s**3*t*b3-E8*b2
        E5=s*s*n-i*b7-ll*b5-t*b4-E8*b3
        E3=s**3*h-ll*b7-t*b6-E8*b5
        Q6=2*i*ll-i*i*b2
        Q5=2*i*t-i*i*b3
        Q3=2*ll*t-i*i*b5
        for p,q,r in [(J6,E6,Q6),(J5,E5,Q5),(J3,E3,Q3)]:
            yield cut(4*o*o*p-4*o*q+r)
    J7=next(root(a))
    slope=sf(J7.derivative('a'),0)
    assert slope.is_constant()
    # J7 is affine in a through s^2. Solve the linear quotient geometrically.
    D=J7.derivative('a')
    assert not D.derivative('a')
    A=cut(-J7.subs({'a':0})*(3-3*D/slope+(D/slope)**2)/slope)
    assert sf(A,0)==6*c/5
    J,P,Q,V=root(A)
    assert not J
    C=Q+2*V
    assert sf(P,0)==-(4*i-o)*(12*i-7*o)/32
    assert sf(Q,0)==-c*(4*i-5*o)*(4*i-o)/80
    assert sf(V,0)==-c*(4*i-3*o)*(4*i-o)/40
    def sub(u,v):
        args=list(R.gens());args[14]=v
        return u.compose(*args)
    def order(u,a0,b0):
        for m0 in u.monoms():
            assert sum(m0[x]for x in (8,9,10,14))>=a0
            assert sum(m0[x]for x in (3,5,7,11,13,15))>=b0
    for u in (sf(P,1),sf(P,2)):order(u,2,0)
    order(sf(Q,1)-(4*i-o)*l,2,1)
    order(sf(C,1),2,1)
    order(sf(C,2)-(8*j*l-4*n*o),2,1)
    assert sub(sf(P,0).derivative('o'),4*i)==-i/2
    assert sub(sf(P,1),4*i)==8*b*i*i-4*i*j
    assert sub(sf(C,0).derivative('o'),4*i)==-3*c*i/5
    assert sub(sf(C,1),4*i)==(48*b*i*i-24*i*j)*c/5
    # Rescale s=i*delta, o=i*R before solving, so there are no negative powers of i.
    def blown(p):
        args=list(R.gens());args[0]=i*s;args[14]=i*o
        return p.compose(*args)/(i*i)
    R1=(16*b*i-8*j)
    R2=64*b*b*i*i-32*b*i*j-32*d*i*i+16*i*k-4*j*j
    value=4+s*R1+s*s*R2
    u,v,w=[cut(sub(blown(p),value))for p in (P,Q,V)]
    assert not u and not w and v==s*s*8*(4*c*i*k-3*c*j*j-10*i*n+5*j*l)/5
    # Other chart: i=s*j*a, o=s*j*h. Normalize l=3*c*j only at the end.
    args=list(R.gens());args[8]=s*j*a;args[14]=s*j*h;args[11]=3*c*j
    U=Mod.get(('I','R'),13)
    ii,rr=U.gens()
    def mod13(p):
        v=sf(p.compose(*args),2)/(j*j)
        if p!=P:v=v/c
        assert all(sum(q)==q[1]+q[15] for q in v.monoms())
        return U.from_dict({(q[1],q[15]):int(x.p)*pow(int(x.q),-1,13)%13 for q,x in v.to_dict().items()})
    p,q,r=map(mod13,(P,Q,V))
    assert p==5*ii*ii+11*ii*rr+2*ii+rr*rr+5*rr
    assert q==5*ii*ii+12*ii*rr+7*ii+4*rr*rr+5*rr
    assert r==10*ii*ii+3*ii*rr+6*ii+10*rr*rr+2*rr+7
    # Test the whole system, including I=0.
    assert p.resultant(q,1).gcd(p.resultant(r,1))==ii
    assert p.subs({'I':0}).gcd(q.subs({'I':0}))==rr
    assert r.subs({'I':0,'R':0})==ii**0*7
    print("Gate: exact parity expansion, both singular scalings, COMB derivatives OK",slope)

gate()
def first_chart():
    R=Mod.get(('H','T','U','V'),13)
    H,T,U,V=R.gens()
    O=H*0;I=H**0
    # Actual powers in Psi over F13, all inputs at degrees >=5.
    r=[O]*29
    for m in range(27):
        q=comb(26,m)*(-H)**(26-m)
        r[m+2]+=q
        r[m]+=T*q
    for m in range(26):r[m]+=comb(25,m)*(-H)**(25-m)*U
    r[13]+=V
    # W=X^14 sum_{k=0}^7 binom(1/2,k)*(Psi/X^28-1)^k
    # directly by compositions, no square root recursion.
    L=[O]+r[27:13:-1]
    p=[I]+[O]*14
    w=p[:]
    a=I
    for k in range(1,8):
        a=a*(3-2*k)/(2*k)
        p=[sum((L[i]*p[j-i]for i in range(1,j+1)),O)for j in range(15)]
        w=[u+a*v for u,v in zip(w,p)]
    W=w[::-1]
    F=[sum((W[i]*W[j-i] for i in range(max(0,j-14),min(14,j)+1)),O)-r[j]for j in range(29)]
    assert not any(F[14:])
    assert W[11]==U/2
    assert F[11].subs({'U':0})==10*H**13*T**2
    assert F[13].subs({'U':0})==H**13*T-V
    i,j,k,l,n=[F[h]for h in (12,10,8,7,5)]
    E=4*W[11]*i*k-3*W[11]*j*j-10*i*n+5*j*l
    X=F[11];Y=F[9]-3*U*i
    # H=1, all U != 0, using exact gcd with two projections.
    A=X.subs({'H':1})
    B=Y.subs({'H':1})
    h=A.resultant(B,1)
    assert h.gcd(A.resultant(i.subs({'H':1}),1))==U**22*(U+11)
    assert h.gcd(A.resultant(E.subs({'H':1}),1))==U**22
    # Independently project in the other direction, exchanging U and T.
    print("H=1: degrees in T,U",A.degrees()[1:3],B.degrees()[1:3],"resultant deg",h.degrees()[2])
    f=A.resultant(B,2)
    for rr in [i,E]:
        y=f.gcd(A.resultant(rr.subs({'H':1}),2))
        assert y==T**17
        assert h.gcd(A.resultant(rr.subs({'H':1}),1)).gcd(B.resultant(rr.subs({'H':1}),1))==U**22
    assert A.subs({'U':0})==10*T*T and B.subs({'U':0})==8*T**3
    assert A.subs({'U':2}).gcd(B.subs({'U':2})).gcd(i.subs({'H':1,'U':2}))==I
    assert A.subs({'U':2,'T':0})==I
    print("Full X,Y first eliminant U^22*(U+11), second U^22. Reverse T^17, triple U^22.")
    sub0=lambda q:q.subs({'H':0,'U':1})
    sub1=lambda q:q.subs({'H':0,'U':1,'T':0})
    assert sub0(X).gcd(sub0(Y))==T
    assert [sub1(q)for q in (i,j,l,E)]==[O,4*I,6*I,5*I]
    print("H=0, U=0 and U unit chart OK")
first_chart()
def tail():
    R=Rat.get(('H','z'))
    H,z=R.gens()
    I=H**0; O=0*H
    # Factor the degree 26 denominator into its two monic factors.
    x=H+z;y=H-z
    def coeff(n,inverse):
        if n<0 or n>26 and not inverse:return O
        f=lambda k:comb(12+k,k) if inverse else (-1)**k*comb(13,k)
        return sum((f(j)*f(n-j)*x**j*y**(n-j)for j in range(n+1)),O)
    A=[coeff(k,False)for k in range(27)]+[O]*6
    B=[coeff(k,True)for k in range(7)]
    def c0(k,i):
        return sum(A[k-i-j]*B[j]for j in range(7-i))
    def hp(k):
        return sum((13*comb(12,j)*(-z*z)**(12-j)*comb(2*j+1,32-k)*(-H)**(2*j+1-32+k)/(2*j+1)
                    for j in range(13)if 2*j+1>=32-k),O)
    assert hp(7)==13*I/25
    def red(r):
        return int(r.p)*pow(int(r.q),-1,13)%13
    T={}
    for i in range(7):
        c=c0(7,i)
        assert all(red(u)==0 for u in c.coeffs())
        for k in range(8,32):
            p=hp(k)-(z**12 if k==19 else O)
            assert all(red(u)==0 for u in p.coeffs())
            q=c0(k,i)-25*c*p/13
            if k==i+13:q+=2*H**13
            if k==i+26:q-=H**26-z**26
            assert all(red(u)==0 for u in q.coeffs())
            if i%2==0 and k%2:
                T[k,i]=q/13
                assert all(a+b==k-i and a%2==1 for a,b in q.monoms())
    assert c0(7,6)==-26*H
    assert T[9,6]==16*H*(575*H**2-3*z**2)/23
    rows=[[red(T[k,6](1,1)/13),red(T[k,6].derivative('z')(1,1)/2),red(T[k,4](1,1))]
          for k in (9,11,13,15)]
    assert rows==[[8,3,9],[9,2,3],[5,2,10],[8,12,4]]
    assert int(nmod_mat(rows[:3],13).det())==11
    for i in range(3):
        assert nmod_mat([[v for j,v in enumerate(r)if j!=i]for r in rows[:2]],13).det()
    print("Full long division including the constant term of inner N, rows",rows)
tail()

def shifted():
    # Divide by (X^2+1)^7 using the relation X^14=-sum_{j=0}^6 C(7,j)*X^(2j)
    U=Mod.get(('D',),13)
    D,=U.gens()
    o=0*D;one=o+1
    def rem(a):
        v=a[:]
        for j in range(len(v)-1,13,-1):
            e=v[j]
            for i in range(7):v[j-14+2*i]-=comb(7,i)*e
        return v[:14]
    odd=[o]*31
    even=[o]*31
    # Odd contribution from -(1/26)*d/dH, including the constraint N's variation.
    for i in range(13):
        c=comb(12,i)*(1-D)**(12-i)
        odd[1+2*i]+=c
        odd[3+2*i]+=c
    for i in range(1,13):
        q=comb(13,i)//13*(one-(1-D)**(13-i))
        even[2*i]+=q
        even[2*i+2]+=q
    assert [rem(even)[k]for k in (12,10,8)]==[5*D**8,(3*D+4)*D**8,(4*D**2+2*D+10)*D**8]
    assert rem(odd)[13]==D**7
    assert odd[25]==D
    def col(v):return [rem(v)[j]for j in (13,11,9,7,5)]
    p=col(odd)
    def w(k):
        z=[o]*31
        z[k]=one
        return z
    def plus(*args):return [sum(row,o) for row in zip(*args)]
    H=plus(w(15),w(13))
    h=col(H)
    assert h==[j*one for j in (7,5,4,4,5)]
    r=[v-p[1]*u/5 for u,v in zip(h,p)]
    assert r[2]==D**7*(D**2-D+5)
    assert r[2].gcd(r[3])==r[2].gcd((3*D+4)*r[3]-10*r[4])==D**7
    for cols,vec,num in [
        ([w(25),w(23),H,w(13)],(10,3,7,1),2),
        ([w(25),w(23),w(21),plus(H,w(13))],(1,0,2,1),10),
        ([w(25),w(23),w(21),w(19)],(9,8,7,1),2)]:
        M=nmod_mat([[int(q(0))for q in col(z)]for z in cols],13).transpose()
        g=nmod_mat(M.tolist()[:3],13)
        assert g.rank()==3
        k,d=g.nullspace()
        assert d==1
        v=nmod_mat(4,1,list(vec),13)
        p=list(map(int,(M*v).entries()))
        assert p[:3]==[0,0,0] and p[3] and vec[0] and (7*p[3]-10*p[4])%13==num
    print("Even remainder and both sets of odd kernels checked")
shifted()

def jacobian():
    # Linearize the full formal roots at y^28(y^2+1)^2.
    from fractions import Fraction
    def neg_three_halves(k):
        x=Fraction(1)
        for j in range(k):x*=Fraction(-3-2*j,2+2*j)
        return x
    def red(u):return u.numerator*pow(u.denominator,-1,13)%13
    c=[(red(-neg_three_halves((9-i)//2)/2),-(-1)**((17-i)//2)) for i in (3,5)]
    assert c==[(8,1),(8,-1)]
    assert nmod_mat([list(t) for t in c],13).det()
    assert 12*pow(7,-1,13)%13!=20*pow(17,-1,13)%13
    print("Outer recovery Jacobian and separation at the root 4 checked")
jacobian()

