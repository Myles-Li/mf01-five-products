"""Score 176, isolated quadratic-quotient points: exclude delta2=0."""
import sys,subprocess
from flint import nmod_mpoly_ctx
from quad_gate import compressed,here,write13,wt
from ordinary27_columns import cases

if not __debug__:raise RuntimeError('enable assertions')

def inputs():
    T,delta,A,B,C,D,c,n2,n3,j1,eta1,F,L=compressed()
    base=cases(2,'quad_high')
    assert len(base)==32 and base[:7]==list(F.values())+[L[0]]
    for p,k in zip([A,B,C,D,c,n2,n3,j1,eta1],[17,18,22,24,1,11,13,10,26]):
        assert {sum(i*w for i,w in zip(m,wt)) for m in p.monoms()}=={k}
    return base+[n2,C]

def formulas():
    # h = g*z^2/delta. The normalized data A,B,C,D are independent here.
    R=nmod_mpoly_ctx.get(('h','A','B','C','D','c','m','u','j1','j2','j3','E1','w'),13)
    h,A,B,C,D,c,m,u,j1,j2,j3,E1,w=R.gens()
    E2=h*C+u*E1
    E3=h*D+m*E1
    d2=j2-u*j1
    d3=j3-m*j1
    q3=h*h*A*(2*B-c*A)
    phi=j1*E2-j2*E1
    psi=4*C*C*d3-4*C*D*d2+A*(2*B-c*A)*d2*d2
    # w = h*C/d2. Multipliers d2, d2^2 clear the denominators.
    f1=j1*h*C-E1*d2
    f2=j2*h*C-E2*d2
    f3=4*j3*h*h*C*C-4*E3*h*C*d2+q3*d2*d2
    assert f1==phi and f2==u*phi and f3==h*h*psi+4*m*h*C*phi
    weights=(5,17,18,22,24,1,3,1,10,11,13,26,16)
    for poly,target in [(phi,37),(psi,57)]:
        assert {sum(i*j for i,j in zip(t,weights)) for t in poly.monoms()}=={target}
    print('Cleared gate identities at weights 37 and 57 OK.')

def check(run=False):
    path=here/'iso_d2.txt'
    prev=path.read_bytes() if path.exists() else None
    write13(path,inputs(),wt)
    if prev is not None:assert path.read_bytes()==prev
    if run:
        out=subprocess.check_output([str(here.parent/'tmp'/'down13.exe'),str(path),
                                     '6','40','1','123456','7','eg:0605600'],text=True)
    else:out=(here/'iso_d2_down13400605600.log').read_text(encoding='utf-8-sig')
    assert 'pass 0 new 2779 terms 3926130 first 2' in out
    assert out.splitlines()[-1]=='zero monomial exponents z,e,g 0 1 1'
    print('Weights and 34 inputs checked; delta2=0 leads to e*g=0.')

if __name__=='__main__':
    formulas()
    check('--rerun' in sys.argv)
