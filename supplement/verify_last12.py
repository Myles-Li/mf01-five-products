"""Subcase (12,14) with p1=0 and L=0. All counts are algebraic."""
from flint import fmpq_mpoly_ctx,fmpq,ctx
from math import comb
from local14 import weight
from lastgate import inputs,zero,write,run
from cluster12end import finite
from truncated_basis import basis
from tail_lift import chart
from square28 import sparse_local,coeff
from special_bal14 import sparse_odd
import sys
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
def curves():
    R=fmpq_mpoly_ctx.get(('r','s','c','d'))
    r,s,c,d=R.gens()
    one=R.constant(1)
    h=coeff([-one],2,9)
    # sqrt((1-z)^7*(1+z)^6*(1+z+c z^2+d z^3)).
    T=coeff([one,c,d],2,9)
    f=sum((-1)**i*comb(3,i)*h[j]*T[9-2*i-j] for i in range(4) for j in range(10-2*i))
    assert 32*f==(c-d)*(5*c**3+c**2+16*c*d+3*c-2*d**2+12*d+5)
    q=f.compose(r,s,c-1,c-1+d)
    assert min(weight(m,(1,1,1,2)) for m in q.monoms())==5
    # Check implicit curve r=r(s), where s is the square error.
    U=coeff([2*(one+r),(one+r)**2+s],4,9)
    V=coeff([-r,c],2,9)
    g=sum((-1)**i*comb(3,i)*h[j]*U[k]*V[9-2*i-j-k] for i in range(4) for j in range(10-2*i) for k in range(10-2*i-j))
    assert g.subs({'r':0,'s':0})==0
    assert 32*g.derivative(0).subs({'r':0,'s':0})==-5*(1+c)**4
    assert 32*g.derivative(1).subs({'r':0,'s':0})==-(1+c)**3
    P=f.compose(r,s,c-2,-c)
    assert P.subs({'c':fmpq(37,5)})==0 and P.derivative(2).subs({'c':fmpq(37,5)})
    y=coeff([2*r,r*r+s],2,10)
    assert not y[9]%s and not y[10]%s
    assert (y[9]//s).gcd(y[10]//s).is_constant()
    print('square polynomial, two implicit curves, ordinary coprimality passed',flush=True)
def orientation():
    # Compute D and the remainder from M_4(x+1) M_2(x-1).
    R=fmpq_mpoly_ctx.get(('r','s','t','u','v','x'))
    r,s,t,u,v,x=R.gens()
    def split(P):
        coef=[R.from_dict({k[:-1]+(0,):a for k,a in P.to_dict().items() if k[-1]==i}) for i in range(7)]
        assert coef[-1]==1 and coef[5]==2
        c=(coef[4]-1)/2
        d=coef[3]/2-c
        Y=P-(x**3+x*x+c*x+d)**2
        assert Y.degrees()[5]<=2
        R2=Y.derivative(5).derivative(5)/2
        R1=Y.derivative(5)-2*x*R2
        return c+1,d-c,R2,R1-2*R2,Y.subs({'x':-1})
    A=x+1;B=x-1
    M=(A**4+r*A**3+s*A**2+t*A+u)*(B*B-r*B+v)
    Y=split(M)
    w=(1,2,3,4,2,1)
    leading=[]
    for h,d in zip(Y,[1,2,2,3,4]):
        assert min(weight(k,w) for k in h.monoms())==d
        leading.append(R.from_dict({k:a for k,a in h.to_dict().items() if weight(k,w)==d}))
    print('special leading coordinates',leading,flush=True)
    from flint import fmpq_mat
    assert fmpq_mat([[h.derivative(i)(0,0,0,0,0,0) for i in range(5)] for h in leading]).rank()==5
    C=split(((A+r)**2+s)*(x*x-r*x+t)**2)
    def first(h,j):return h.derivative(j).subs({'r':0,'s':0})
    assert first(C[3],1)==-2*(t+1) and first(C[3],0)==0
    assert first(C[1],0)==t+1 and first(C[1],1)==-1
    J=split(((B+r)**2+s)*(x*x+(2-r)*x+t)**2)
    assert first(J[2],1)==t+3 and first(J[2],0)==0
    assert first(2*J[0]+J[1],0)==t+3
def bounds():
    N=lambda d:sum((d-3*i)//2+1 for i in range(d//3+1))
    assert N(95)-N(86)==140
    M=lambda d:sum(d-2*i+1 for i in range(d//2+1))
    assert M(32)-M(27)==79
    num=0
    for j in range(1,4):
        for k in range(33-2*j,35):
            cost=2*k+3*j
            assert 2*j+k>32 and 95-cost+1>18 and 95-cost+3*j>25
            num+=1
    assert num==18
    for i in range(13):
        for j in range(7):
            if i+2*j>12:continue
            b=max(4,(33-i-2*(j+1)+1)//2)
            cost=4*(j+1)+3*i+3*b
            assert cost<=70 and 2*(j+1)+i+2*b>32
    for j in range(1,19):
        for i in range(19-j):
            s=next(l for l in range(11) if (95-i-4*j-3*l)%2==0 and i+2*j+3*l>25)
            assert i+4*j+3*s<=95
    print('weight bounds passed',flush=True)
def boundary():
    F,w=chart(12,True,18)
    B=sparse_local([f for f in F if f],18,w)
    assert B[:4]==(34,190,34,156)
    F,w=chart(12,False,25)
    T=sparse_odd(F,25,w,(1,0,1))
    assert T[:4]==(129,335,129,206)
    print("infinity",B[:4],T[:4],flush=True)
def main():
    curves()
    orientation()
    bounds()
    boundary()
    if '--quick' in sys.argv:return
    n=basis(finite(),(1,2,3,4,2),32,(4,3,2,1,0),0,True)[0]
    assert n==592
    assert 140+(n-79)+18+28+(156-19)+(206-13)==1029
    R,w,P=inputs(12,14,(1,))
    path='tmp/last12-103.txt'
    write(path,zero(P),w,103)
    if '--global' in sys.argv:
        out=run(path,w,95)
        print(out.splitlines()[-1])
        assert out.strip().endswith('weight 95 columns 455370 codimension at most 1029')
    else:print('global rank omitted')
if __name__=='__main__':main()
