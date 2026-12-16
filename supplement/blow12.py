"""(12,14) with p1=p3=0. Resolve the plane of even candidates by retaining
the direction of its odd part. T is l/f. L=0 chart when f vanishes is separate.
"""
from flint import fmpq_mpoly_ctx,fmpq,ctx
from math import comb
from quartic28 import evaluate
from centered_system import W6
from local14 import weight
ctx.threads=1
def system12(usef=True):
    R=fmpq_mpoly_ctx.get(('s','t','a','f')) if usef else fmpq_mpoly_ctx.get(('a','b','l'))
    if usef:
        ratio,t,a,f=R.gens()
        l=t*f
        h=f
        w=(1,2,2,5)
        b=208*(ratio+1+t/2)/69+7*a*a/8-a*t
    else:
        a,b,l=R.gens()
        f=a*0
        h=l
        w=(2,4,4)
    g=3*(a*l+b*f)/4-21*a*a*f/32
    d=-l-23*g/24
    c=-f-l/2+23*g/52
    X=[R.constant(0)]*33
    for i,n,y in [(0,16,R.constant(1)),(0,15,a),(0,14,b),(0,13,c),(0,12,d),(1,13,f),(1,12,l)]:
        for j in range(n+1):X[2*j+i]+=y*((-1)**(n-j)*comb(n,j))
    for j in range(12):X[2*j+1]+=g*(23*(-1)**(11-j)*comb(11,j))/(2*j+1)
    assert all(not sum(comb(j,k)*X[j] for j in range(k,33)) for k in range(1,14))
    assert all(not sum((-1)**(j-k)*comb(j,k)*X[j] for j in range(k,33)) for k in range(1,12))
    F=evaluate(X[::-1])
    assert not F[0]
    terms=[]
    for d,v in zip(W6[1:],F[1:]):
        if d%2:
            assert not v%h
            v=v//h
            d-=w[-1]
        assert all(weight(m,w)<=d for m in v.monoms())
        terms.append((max(weight(m,w) for m in v.monoms()),v))
    return R,w,terms,g
def write12(h,w,path,p=79):
    with open(path,'w',encoding='ascii') as st:
        print(p,len(h),file=st)
        for d,f in h:
            print(d,len(f),file=st)
            for m,c in f.to_dict().items():print(*m,int(c.p)*pow(int(c.q),-1,p)%p,file=st)
def test(usef=True,D=62):
    import subprocess
    R,w,F,g=system12(usef)
    path='tmp/compress12-%d.txt'%usef
    write12(F,w,path)
    return subprocess.check_output(['tmp/cenrank.exe',path,str(len(w)),str(D),'1',''.join(map(str,w))],text=True)
if __name__=='__main__':
    for b in (True,False):
        R,w,F,g=system12(b)
        print(b,[(d,len(v),v.degrees()) for d,v in F])
        print(test(b)[-600:])
