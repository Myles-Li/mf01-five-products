"""k=1. Test whether a cubic can divide all four high polynomials on an F9 line."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,write13,nmod_mpoly_ctx
if not __debug__: raise RuntimeError("enable assertions")

def data():
    S,F,L,J,E,q,P=data_gen(1)
    z,a,b,c,d,e,g=S.gens()
    D=F[9].derivative(6)
    H=F[9].derivative(5)
    A=F[9]-D*g-H*e
    assert D.derivative(3)==S.constant(2) and not D.derivative(4)
    assert H.derivative(4)==S.constant(2)
    assert not A.derivative(5) and not A.derivative(6)
    # Replace c by D, g by the slope tau, d by the intercept rho.
    c0=c-(D-c)/2
    d0=(d-(H+D*g)/2).compose(z,a,b,c0,d,e,g)
    def subst(f):return f.compose(z,a,b,c0,d0,e,g*e+d)
    assert subst(D)==c and subst(H)==-c*g
    f9=c*d+subst(A)
    assert subst(F[9])==f9
    R=F[19]-(11*z+a)*F[18]/6
    polys=[subst(f)for f in [F[17],F[18],R,F[21]]]
    def coeff(f,i):
        return S.from_dict({m[:5]+(0,m[6]):v for m,v in f.to_dict().items()if m[5]==i})
    blocks=[]
    for f,n in zip(polys,(3,3,3,4),strict=True):
        assert f.degrees()[5]==n
        vec=[coeff(f,j)for j in range(n,-1,-1)]
        assert sum(u*e**(n-j) for j,u in enumerate(vec))==f
        blocks.append(vec)
    return f9,blocks

def systems():
    f9,blocks=data()
    cubics=blocks[:3]
    P=blocks[3]
    eq=[f9]
    for i,v in enumerate(cubics):
        for u in cubics[i+1:]:
            for s in range(4):
                for t in range(s+1,4):
                    eq.append(v[s]*u[t]-v[t]*u[s])
    for u in cubics:
        for v in cubics:
            for j in range(1,4):
                top=v[0]*P[j+1]-(v[j+1]*P[0]if j<3 else 0)
                eq.append(u[0]*top-(v[0]*P[1]-v[1]*P[0])*u[j])
    weights=(1,1,2,3,6,5,1)
    def degree(f):
        ds={sum(i*j for i,j in zip(m,weights,strict=True))for m in f.monoms()}
        assert len(ds)==1
        return ds.pop()
    arr=[f for f in eq if f and degree(f)<=26]
    assert len(arr)==36 and sum(map(len,arr))==80821
    assert all(f.degrees()[5]==0 for f in arr)
    B=nmod_mpoly_ctx.get(('z','a','t','b','D','aux','r'),13)
    src=(0,1,6,2,3,5,4)
    eq=[B.from_dict({tuple(m[k]for k in src):x for m,x in f.to_dict().items()}) for f in arr]
    z,a,t,b,D,aux,r=B.gens()
    yield 'k1d',eq+[aux-z**2*D],'zero monomial exponents z,e,g 17 0 1'
    yield 'k1d0',[f.subs({6:0}) for f in eq if f.subs({6:0})]+[aux-z**2*D,r-t*z**5],'zero monomial exponents z,e,g 13 0 1'

def check(run):
    for name,eq,expected in systems():
        path=here/(name+'.txt')
        old=path.read_bytes() if path.exists() else None
        write13(str(path),eq,(1,1,1,2,3,5,6))
        if not run: assert old==path.read_bytes()
        for exe in ('shift13','downcross13'):
            log=here/(name+'_'+exe+'.log')
            if run:
                out=subprocess.check_output([str(here.parent/'tmp'/(exe+'.exe')),str(path),'6','26','1','112356','6','eg:056050'],text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
                log.write_text(out,encoding='ascii')
            result=log.read_text(encoding='ascii').splitlines()[-1]
            print(name,exe,result,flush=True)
            assert result==expected

if __name__=='__main__':check(sys.argv[1:]==['run'])
