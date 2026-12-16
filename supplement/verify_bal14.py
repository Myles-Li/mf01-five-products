"""Independent arithmetic checks for excluding (14,14). Use --global for the modular upper rank."""
import sys,os,subprocess
from math import comb
from flint import fmpq,fmpq_poly,ctx
from layer_audit import write,coefficients
from tail28 import z
from balanced import equation14
from special_bal14 import localfull,sparse_odd
from symmetric28 import verify
from verify28 import boundary
from local14 import weight
from square28 import coeff
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')

def check_analytic(F):
    # Independent variable basis from the derivative condition.
    R=F[9].context()
    c,d,u,v,g=R.gens()
    M=[R.constant(1),2*c,c*c+2*d,2*c*d+u,d*d+v]
    Q=[]
    for i in range(6):
        w=(M[i]*(32-i) if i<5 else 27*g)
        if i>=2:w-=(6-i)*M[i-2]
        Q.append(w)
    p=[sum(Q[j]*((-1)**((k-j)//2)*comb(13,(k-j)//2))
           for j in range(min(5,k)+1) if (k-j)%2==0)/(32-k) for k in range(26)]
    def power(t,n):
        h=[p[0]]
        for i in range(1,n+1):
            h.append(sum(((1+t)*j-t*i)*p[j]*h[i-j] for j in range(1,i+1))/(t*i))
        return h
    B=power(4,8)[::-1]
    S=power(2,16)[::-1]
    def sq(y,k):return sum(y[i]*y[k-i] for i in range(k+1))
    G=[sq(S,i)-p[32-i] if i>=7 else S[0]*0 for i in range(16)]
    L={}
    for i in range(4,0,-1):
        L[i]=G[8+i]
        for j in range(9):G[i+j]-=L[i]*B[j]
    assert F=={9:sq(B,7)-S[7],17:G[15],18:G[14],19:G[13],
               21:L[3]-B[7]*L[4]/2,25:G[7]-B[7]*G[8]}
    # Check all local equations also by direct substitution into F.
    r,h,s,k,g=localfull(0)[0].context().gens()
    C=r
    D=-1+h+s-r**2/2
    U=4*k-2*r*(D+1)
    V=4*s-r**2-(D+1)**2
    ff=[y.compose(C,D,U,V,g) for y in F.values()]
    assert ff==localfull(0)
    return ff

def ordinary(F):
    R=F[9].context()
    c,d,u,v,g=R.gens()
    f0=F[9].subs({'u':0,'v':0,'g':0})
    for j in (17,18,19,21,25):assert not F[j].subs({'u':0,'v':0,'g':0})
    assert min(sum(t) for t in f0.compose(c,d-1,u,v,g).monoms())==5
    f=f0.compose(-1-c,c,u,v,g)
    Q=715*z**4-4004*z**3+9042*z**2-10052*z+4859
    assert f*32768==(c+1)**5*(715*c**4-4004*c**3+9042*c*c-10052*c+4859)
    assert Q(1)*Q(-1)!=0 and Q.gcd(Q.derivative()).degree()==0
    y=coeff([c,c*c/4+d],2,10)
    assert all((y[j]//d)*d==y[j] for j in (9,10))
    assert (y[9]//d).gcd(y[10]//d).is_constant()
    assert all(all(weight(t,(1,2,3,4,5))==j-2 for t in (y[j]//d).monoms()) for j in (9,10))
    series=(sum(z**i for i in range(7))*sum(z**(2*i) for i in range(4)))
    assert series.degree()==12 and series(1)==28
    for i in range(13):
        for j in range((12-i)//2+1):
            b=max(0,18-2*j-i,13-2*j)
            assert b+2*(j+1)+i>=20 and b+2*(j+1)>=15
            assert 3*(j+1)+2*(i+b)+3<=57
    return 112

def count():
    # Odd homogeneous square sector and its two-variable local truncation.
    square=comb(42,2)-comb(38,2)
    special=sum(20-i for i in range(1,20,2))-sum(15-i for i in range(0,15,2))
    assert (square,special)==(158,36)
    def N(d):return sum(d+1-2*i for i in range(d//2+1))
    assert N(21)-sum(N(21-j) for j in (15,16,17))-11==84
    assert N(21)-3*N(5)-11>=84
    # With all three orders at least 16 the estimate improves to 85.
    for k in range(1,24):
        if k<=21:assert 81-3*k-6>=1
        if k%2:
            n=4 if k<=5 else 1
            assert 81-3*k-4*(n-1)>=2
        if k%4==1 and k<=9:assert 81-5*k>=0
    return square,special

def run():
    os.makedirs('tmp',exist_ok=True)
    F=equation14()
    ff=check_analytic(F)
    print("six forms from the derivative and local substitution agree",flush=True)
    write(F,79,'tmp/bal14.txt')
    a,b=count()
    C=ordinary(F)
    w=(1,1,2,2,9)
    assert [min(weight(t,w) for t in f.monoms()) for f in ff]==[5,9,9,9,9,9]
    L=sparse_odd(ff,19,w,(1,0,0,1,1))
    assert L[:4]==(1377,1480,1135,345)
    print("square",a,"special extra",L[3]-b,"ordinary extra",C,flush=True)
    boundary()
    axial=verify(14,2,True)+verify(14,0,True)
    total=a+L[3]-b+C+4*84+3*2+axial
    print('independent conditions',total,flush=True)
    assert total==972
    if '--global' in sys.argv:
        exe='tmp/balrank.exe' if sys.platform=='win32' else './tmp/balrank'
        out=subprocess.check_output([exe,'tmp/bal14.txt','5','81','2'],text=True)
        print(out,flush=True)
        assert out.strip().endswith('weight 81 columns 198145 codimension at most 972')
    else:print('global rank omitted')
if __name__=='__main__':run()
