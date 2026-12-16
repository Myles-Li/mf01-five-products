"""A common Hilbert growth bound for all four order sum 27 cases."""
from slice_common import *
from centered_system import coeffs
from square28 import coeff
from hard_family import high
from flint import fmpq_mpoly_ctx,fmpq
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("assertions required")
def sqfree(f,i,n):
    assert f.degrees()[i]==n and f.gcd(f.derivative(i)).is_constant()
def ordinary(A):
    R=fmpq_mpoly_ctx.get(('c','d'));c,d=R.gens();one=R.constant(1)
    B=28-A
    q=coeffs(A+1,B+1,4)
    h=coeffs(A//2+1,B//2+1,9)
    p=[one,2*c,c*c+2*d,2*c*d,d*d]
    p2=sum(q[2-i]*p[i]for i in range(3))
    X=sum(q[4-i]*p[i]for i in range(5))-p2**2
    F=coeff([one*h[1]+c]+[h[i]+c*h[i-1]+d*h[i-2]for i in range(2,10)],2,9)[-1]
    def top(T,k):
        assert all(weight(t,(1,2))<=k for t in T.monoms())
        return R.from_dict({m:a for m,a in T.to_dict().items()if weight(m,(1,2))==k})
    assert top(F,9).gcd(top(X,4)).is_constant()
    # c+d separates all 18 roots, X has constant leading coefficient in c.
    U=X.compose(c,d-c)
    assert U.degrees()[0]==4 and U.derivative(0).derivative(0).derivative(0).derivative(0)==-24
    res=F.compose(c,d-c).resultant(U,0)
    sqfree(res,1,18)
    for q in [p2,one+c+d,one-c+d]:
        # Eliminate d using the indicated linear equation.
        r=q.derivative(1);assert r and r.is_constant()
        v=d-q/r(0,0)
        assert F.compose(c,v).gcd(X.compose(c,v)).is_constant()
    print('ordinary',A,B,'18 simple points',flush=True)
def boundary():
    R=fmpq_mpoly_ctx.get(('c','d'));c,d=R.gens();one=R.constant(1)
    F=coeff([one,c,d],2,9)[-1]
    X=c*c+2*d-(1+2*c)**2
    v=d-X/2
    f=F.compose(c,v)
    sqfree(f,0,6)
    assert f.gcd(v*(1+2*c)).is_constant()
    # Even directions at infinity. Solve f18 by the coefficient of x^-2
    # in sqrt(P), after putting p2=p4=1.
    U=coeff([one,one,c],2,9)[-1]
    sqfree(U,0,3)
    assert U(0,0)
    print('boundary: 6 simple squares, 3 even',flush=True)
def even():
    R,P,H=high()
    a,b,C,D,E,F,g=R.gens();z=a*0
    base=[a,b,z,z,z,z,z]
    K=715*a**6-4004*a**4*b+6160*a*a*b*b-2240*b**3
    assert H[2].compose(*base)==-a*(a*a-4*b)*K/32768
    h=(a-16)**2+15*a-120
    r=H[2].compose(a,h,z,z,z,z,z)
    sqfree(r,0,9)
    assert r.gcd(a-16).is_constant()
    # A=0 has a thicker branch. Use s=C as a dummy in the substitution below.
    s=C
    lift=[-32*s+64*s*s,b,-28*b*s,32*s,-128*s*s,28*b*s,z]
    for u in H:
        assert not (u.compose(*lift)%(s**3))
    # Check the odd first-order correction at all even roots by direct
    # substitution. The unadjusted even equation is resolved separately.
    for i,u in enumerate(H):
        if i==2:continue
        y=u.compose(a,b,-28*b*s,32*s,30*a*s,28*b*s,z)
        assert not (y%(s**2)) or not ((y%(s**2))%H[2].compose(*base))
    print('finite even roots and formal corrections checked',flush=True)
def hX(a,cached):
    p=103
    b=27-a
    path=f'tmp/sc{a}-{b}-{p}.txt'
    S,w,P=slice_system(a,b)
    F=forms(P)[0]
    assert w==(1,2,3,5,6)
    tmp=Path(f'tmp/slice_all_{a}.txt')
    if cached:
        verify=path+'.new'
        write(verify,F,w,p)
        assert Path(verify).read_bytes()==Path(path).read_bytes()
        text=tmp.read_text()
    else:
        write(path,F,w,p)
        text=run(path,w,79,1,exe='allrank')
        tmp.write_text(text)
    lines=[l.split()for l in text.splitlines()if 'dim_bound' in l]
    assert [int(l[0])for l in lines]==list(range(80))
    h=[int(l[2])for l in lines]
    assert h[3::4]==[7,37,121,303,631,1137,1811,2597,3387,4042,4433,4478,4168,3568,2798,1999,1289]+{
        10:[739,388,267],11:[738,370,213],12:[738,380,249],13:[738,376,246]}[a]
    # p2=p4=0. A string of 6 zero layers implies all higher ones are zero.
    R,u,Q=inputs(a,b,(2,4))
    assert u==(1,3,5,6)
    write(path+'.pair',forms(Q)[0],u,p)
    text=run(path+'.pair',u,79,1,exe='allrank')
    assert all(any(l.startswith(f'{d} dim_bound 0 ')for l in text.splitlines())for d in range(74,80))
    return h
def count(a,H):
    m=((a if a%2 else 27-a)+1)//2+1
    def bound(d):
        e=3 if d>=13 else 0
        u=6*sum(1 for i in range(14)if i+3+10<=d)
        f=18*sum(1 for i in range(m)if 14+10+5*i<=d)
        t=15 if a==13 and d>=59 else 0
        return e+u+f+t
    assert bound(79)==H[79]
    total=sum(H[3:79:4])
    used=sum(bound(d)for d in range(3,79,4))
    print('pair',a,27-a,'thickness',m,'slice',H[79],'total',total,'used',used,'bound',total-used,flush=True)
if __name__=='__main__':
    for A in (10,12,14):ordinary(A)
    boundary();even()
    for a in range(10,14):count(a,hX(a,'--cache' in sys.argv))
