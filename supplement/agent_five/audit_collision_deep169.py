"""Local proof audit: exact Jacobian over Q and independent finite layer tests.
Does not import the original proof modules. Run with tmp/deps on PYTHONPATH.
"""
from fractions import Fraction as F
from math import comb
from flint import fmpq_mat,nmod_mat,fmpq_mpoly_ctx,ctx
ctx.threads=1
if not __debug__:raise RuntimeError("assertions required")
def red(x,p=13):
    u=F(str(x))
    return u.numerator*pow(u.denominator,-1,p)%p
def power(j):return [F(int(i==j)) for i in range(33)]
def linear(v,b):return [x*b for x in v]
def product(v,w):return [sum(v[r]*w[k-r] for r in range(k+1)) for k in range(33)]
def Y(n):return [F(comb(n,j//2)*(-1)**(n-j//2))if j%2==0 and j<=2*n else F(0)for j in range(33)]
def mat(v):return fmpq_mat([[str(x)for x in r] for r in v])
def jacobian():
    O=power(33)
    N=[power(1),linear(power(0),-1)]+[linear(product(power(j),Y(1)),2)for j in range(3)]+[power(5),power(6)]
    q=mat([r[:7]for r in N]).transpose()
    assert red(q.det())
    # Exact derivative of the antiderivative direction, including all its 13-multiples.
    gh=O[:]
    for j in range(13):gh[2*j+1]=F(-13*comb(12,j)*(-1)**(12-j),2*j+1)
    upper=[linear(product(power(j),Y(7)),2)for j in range(17)]
    upper+=[linear(product(power(j),Y(13)),-1)for j in (5,6)]+[gh]+[O]*4
    lower=[power(j)for j in range(17)]+[O]*3+[linear(product(power(1),Y(6)),7)]+[product(power(j),Y(7)) for j in range(3)]
    A=mat([r[13:33]+s[13:17]for r,s in zip(upper,lower)]).transpose()
    assert red(A.det())
    row=[j%2 for j in list(range(13,33))+list(range(13,17))]
    col=[j%2 for j in range(17)]+[1,0,1,1,0,1,0]
    inv=A.inv()
    for i in range(24):
        for j in range(24):
            assert red(inv[i,j]) in range(13)
            if col[i]!=row[j] or i<20<=j:assert not inv[i,j]
    print("Exact determinants N and 24-by-24 system:",q.det(),A.det(),"residues",red(q.det()),red(A.det()))
def cutroot():
    b=[F(1)]
    for j in range(1,8):
        b.append((F((-1)**j*comb(13,j))-sum(b[k]*b[j-k]for k in range(1,j)))/2)
    assert all(red(b[j])==0 for j in range(1,8))
    e=[F((-1)**j*comb(13,j))-sum(b[k]*b[j-k]for k in range(8) if 0<=j-k<8)for j in range(15)]
    assert not any(e[:8])
    assert [red(q,169)for q in e[8:]]==[104,130,117,91,13,168,0]
    # X^(2j+1)=X*(1+Y)^j mod Y^7
    def Xodd(j):
        return [sum(comb(j,h)*comb(h,i)*(-1)**(h-i)for h in range(i,min(6,j)+1))%13 for i in range(6,-1,-1)]
    def oddY(j):return [(comb(j,h)*(-1)**(j-h))%13 if h<=j else 0 for h in range(6,-1,-1)]
    a,b,c,d=oddY(6),oddY(5),[(u-v)%13 for u,v in zip(Xodd(7),Xodd(6))],Xodd(6)
    M=nmod_mat([a[:6],b[:6],c[:6],d[:6]],13).transpose()
    N=nmod_mat(M.tolist()[:3],13)
    assert nmod_mat([[r[i]for i in (0,2,3)]for r in N.tolist()],13).det()
    assert N.rank()==3
    v=nmod_mat(4,1,[10,2,9,1],13)
    assert list(map(int,(M*v).entries()))==[0,0,0,12,7,4]
    assert (7*12-2*7)%13==5
    print("Two successive collision layers:",M)
jacobian();cutroot()
def deep_root():
    # At N=1, t=-2, use the ordinary binomial expansion at infinity.
    A=[F(0)]*33
    for j in range(14):
        A[2*j]=F(comb(13,j)*(-1)**(13-j))
    H=[F(0)]*33
    for j in range(13):H[2*j+1]=F(13*comb(12,j)*(-1)**(12-j),2*j+1)
    base=[x-2*y for x,y in zip(A,H)]
    P=[F(1)]+[F(0)]*13; total=P[:]; binom=F(1)
    for n in range(1,14):
        binom*=F(3-2*n,2*n)
        P=[sum((base[26-i]*P[k-i]for i in range(1,k+1)),F(0))for k in range(14)]
        total=[x+binom*y for x,y in zip(total,P)]
    S=total[::-1]+[F(0)]*19
    R=[x-y for x,y in zip(product(S,S),base)]
    assert not any(R[13:])
    # Two linearized equations by direct monic division by the exact S.
    def derivative(direction):
        f=direction[:]
        for k in range(32,12,-1):
            c=f[k]
            assert k<=29 or not c
            for j in range(14):f[k-13+j]-=c*S[j]
        assert not any(f[13:])
        return [-x for x in f]
    D=derivative(H)
    E=derivative([F(0)]+A[:-1])
    table=[[red(R[j]/169),red(D[j]/13),red(E[j]/13)]for j in range(12,2,-1)]
    assert table[:3]==[[5,2,0],[4,0,10],[8,5,0]]
    assert nmod_mat(table[:3],13).det()
    assert all(not red(R[j],169)for j in range(3,13))
    print("Deep root: low-weight constants and first derivatives, degrees 12 down to 3",table)
    assert comb(13,6)//13%13==2 and pow(50,-1,13)==6
    assert [i for i in range(13) if (2+6*i*i)%13==0]==[2,11]

def translated():
    # Center switch on ALL terms 0..12. Check triangularity, then the two-column and three-column tests.
    A=nmod_mat([[comb(k,j)*(-1)**(k-j) if k>=j else 0 for k in range(13)] for j in range(13)],13)
    assert all(not A[j,k]for j in range(3,13)for k in range(3))
    assert nmod_mat([r[3:]for r in A.tolist()[3:]],13).det()==1
    def mono(i):return [int(j==i) for j in range(13)]
    V=[(-1)**k*(k+1) for k in range(13)]
    H=A*nmod_mat([mono(12),mono(11),mono(10),V],13).transpose()
    assert [int(H[i,3])for i in range(13)]==mono(11)
    rows=[list(map(int,H.tolist()[j]))for j in (11,9)]
    assert rows==[[1,1,0,1],[1,3,3,0]]
    for ids in [(0,3),(0,1)]:
        assert nmod_mat([[r[i]for i in ids]for r in rows],13).det()
    for ker,pair,val in [([-3,1,0,2],[10,12,2,4],9),([3,-3,2,0],[3,12,8,11],4)]:
        v=H*nmod_mat(4,1,ker,13)
        assert not v[11,0] and not v[9,0]
        i,j,l,n=[int(v[k,0])for k in (12,10,7,5)]
        assert [i,j,l,n]==pair and (j*l-2*i*n)%13==val
    print("Translation and two nonzero obstructions checked")

def split25():
    R=fmpq_mpoly_ctx.get(('u','d','k'))
    u,d,k=R.gens()
    p=u**26+d*u**25+k*u**13
    w=u**6*(u+d)**7+(k-d**13)/2
    r=w*w-p-d**14*u**12-(7*d*u**12+21*d*d*u**11)*(k-d**13)
    assert all(q[0]<11 or not red(v)for q,v in r.to_dict().items())
    print("Nonintegral antiderivative chart checked")
deep_root();translated();split25()
def gate():
    labels=['p','a','b','c','d','e','f','g','i','j','k','l','m','n','w','W6','W5','W4','W3','W2','W1','W0','F4','F3','F2','F1','F0']
    R=fmpq_mpoly_ctx.get(tuple(labels))
    vals=R.gens()
    p,A,b,c,d,e,f,g,i,j,k,l,m,n,w=vals[:15]
    O=0*p;I=p**0
    def coeff(q,k):
        return R.from_dict({(0,)+m[1:]:r for m,r in q.to_dict().items()if m[0]==k})
    def low(q):
        return R.from_dict({m:r for m,r in q.to_dict().items()if m[0]<8})
    def conv(a,b,k):
        return sum((a[r]*b[k-r]for r in range(max(0,k+1-len(b)),min(k+1,len(a)))),O)
    # Full available S coefficients. Only S7 and above determine [X^7](B^2-S).
    S=[I,O,I,A*p**3]+[u*p**(r-2)for r,u in enumerate([b,c,d,e,f,g,*vals[15:22]],4)]
    B=[I]
    for r in range(1,9):B.append((S[r]-conv(B,B,r))/2)
    J=[conv(B,B,r)-S[r]for r in range(17)]
    assert J[9].degrees()[1]<=1 or all(m[0]>=8 or m[1]<=1 for m in J[9].monoms())
    # Solve J7 by exact rational recursion to every layer entering the two odd rows.
    def plug(q,idx,v):
        a=list(vals);a[idx]=v
        return q.compose(*a)
    h=O
    for r in (3,5,7):
        h-=p**(r-3)*coeff(plug(J[9],1,h),r)*16/5
    assert not low(plug(J[9],1,h))
    # Here F0,F1,F2 are arbitrary independent low terms, even if divided by a very small scale.
    G=[i,O,j*p*p,O,k*p**4,l*p**5,m*p**6,n*p**7]+[q*p**r for r,q in enumerate(vals[22:],8)]
    L=[i,O,j*p*p-i/2,2*(G[5]-i*B[5]-(j*p*p-i/2)*B[3])]
    G[3]=L[3]+i*B[3]
    E=[G[r+4]-conv(B,L,r+4)for r in range(9)]
    Q=[conv(L,L,r)for r in range(9)]
    assert not E[1]
    raw=[4*w*w*J[r+8]-4*w*(E[r]-E[0]*B[r])+Q[r]-Q[0]*B[r]for r in (2,3,5)]
    # Before any power truncation, no dependence at all on F0..F2, W0..W2.
    for q in raw:
        assert all(not sum(mon[idx] for idx in (19,20,21,24,25,26)) for mon in q.monoms())
    assert all(not low(q) or all(mon[0]>=3 for mon in q.monoms())for q in raw[1:])
    P,Q,T=[low(plug(q,1,h))for q in raw]
    C=Q+2*T
    assert coeff(C,3)==-c*(4*i-w)*(20*i-17*w)/80
    assert plug(coeff(C,3),14,12*i/7)==64*c*i*i/245
    assert coeff(P,0)==-(4*i-w)*(12*i-7*w)/32
    assert coeff(Q,3)==-c*(4*i-5*w)*(4*i-w)/80
    for q in [coeff(Q,5)-(4*i-w)*l,coeff(C,5),coeff(C,7)-8*j*l+4*n*w]:
        assert not q.subs({'c':0,'e':0,'g':0})
    w1=4*i+(16*b*i-8*j)*p**2
    assert not coeff(plug(P,14,w1),0)and not coeff(plug(P,14,w1),2)
    assert not coeff(plug(C,14,w1),3)and not coeff(plug(C,14,w1),5)
    assert not (coeff(plug(C,14,w1),7)-(8*j*l-16*i*n)).subs({'c':0,'e':0,'g':0})
    print("Exact gate rows, low-term independence, root discrimination and cancellation OK")
gate()

