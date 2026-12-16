"""Weight-7 and weight-9 second-coordinate classes for k=1."""
from pathlib import Path
import sys,subprocess
from math import comb
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,root,prod,nmod_mpoly_ctx,write13,wt
from lastgate import forms
if not __debug__:raise RuntimeError("enable assertions")

def sq(v):return prod(v,v,2*(len(v)-1))
def theta(P):return 10*P[1]**3+3*P[1]*P[2]+2*P[3]
def gate():
    T,F,L,J,E,Q,P=data_gen(1)
    z,a,b,c,d,e,g=T.gens()
    K=4*a*c+5*b**2+3*d
    H=theta(P)
    assert H==F[9].derivative(6)
    Z=0*z
    rows=[[j,-h,k,Z]for j,h,k in zip(J,E,Q,strict=True)]+[[Z,j,-4*h,k]for j,h,k in zip(J,E,Q,strict=True)]
    cw=[16,0,-16,-32]
    rw=[26,27,29,10,11,13]
    for r,i in zip(rows,rw,strict=True):
        for f,j in zip(r,cw,strict=True):
            assert all(sum(x*y for x,y in zip(wt,m,strict=True))==i-j for m in f.monoms())
    return T,F,K,H,rows

def check_formula():
    T=nmod_mpoly_ctx.get(('z','a','b','u'),13)
    z,a,b,u=T.gens();I=z**0;O=0*z
    def calc(P):
        P=P+[O]*(33-len(P))
        F,L,J,E,q=forms(P)
        assert all(not v for i,v in F.items()if i!=9)
        assert not any(L) and not any(q)
        G=[J[i]*E[j]-J[j]*E[i] for i,j in [(0,1),(0,2),(1,2)]]
        return F[9],J,E,G
    def common(f,v):
        for t in v:f=f.gcd(t)
        return f
    def finite(A):return prod([I]+[O]*25+[-z**26],A,32)
    Y=[I,-z];D=[I,a,b]
    Y16=[comb(16,i)*(-z)**i for i in range(17)]
    f,J,E,_=calc(prod(Y16,sq(D),20))
    assert common(f,J)==a**2-4*b
    assert not any(E)
    # Directly check K4 on a quintic with a quadruple root.
    Q=prod([I,u-z],[comb(4,i)*a**i for i in range(5)],5)
    assert not 4*Q[1]*Q[3]+5*Q[2]**2+3*Q[4]
    f,J,E,G=calc(finite(sq(prod(Y,D,3))))
    assert common(f,G)==1
    f,J,E,G=calc(finite(sq(prod(sq(Y),[I,a],3))))
    assert not f and any(G)
    s=finite(prod(sq(prod(Y,[I,a],2)),[I,O,b],6))
    f,J,E,G=calc(s)
    assert common(f,G)==z-a
    assert f.derivative(1).compose(z,z,b,O)==11*(z**2+b)**4
    s=finite(prod(sq(prod(Y,[I,a],2)),[I,u,b],6))
    assert not forms(s)[0][9].compose(z,z+u,b,u)
    assert not theta(s).compose(z,z+u,b,u)
    f,J,E,G=calc(sq([I,a,b,u]))
    assert common(f,J)==1
    f,J,E,G=calc(prod(sq([I,a,b]),[I,O,u],6))
    assert common(f,G)==a
    # Theta is the centered cubic of the upper sextic and vanishes for every translated even one.
    M=[I,O,a,O,b,O,z]
    N=[sum((M[j]*comb(6-j,i-j)*u**(i-j)for j in range(i+1)),O)for i in range(7)]
    assert not theta(N)
    print('Boundary factors verified')

def check(run):
    check_formula()
    T,F,K,H,rows=gate()
    z,a,b,c,d,e,g=T.gens()
    dp=d-K/3
    assert not dp.derivative(4)
    path=here/'k1k4s.txt'
    old=path.read_bytes()if path.exists()else None
    write13(str(path),[f.compose(z,a,b,c,dp,e,g)for f in F.values()]+[d-z**4],wt)
    assert old is None or old==path.read_bytes()
    for exe,name in (('down13','k1k4s.log'),('downcross13','k1k4scross.log')):
        log=here/name
        if run:
            out=subprocess.check_output([str(here.parent/'tmp'/(exe+'.exe')),str(path),'6','43','1','123456','7','eg:0605600'],text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
            log.write_text(out,encoding='ascii')
        lines=log.read_text(encoding='ascii').splitlines()
        assert [int(x.split()[3]) for x in lines if x.startswith('pass ')]==[30,356,2057]
        assert lines[-1]=='zero monomial exponents z,e,g 0 0 1'
        print(exe,lines[-1])

if __name__=='__main__':check(sys.argv[1:]==['run'])
