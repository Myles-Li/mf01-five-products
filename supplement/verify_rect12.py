"""Global upper bound for centred (12,14). This alone is not an exclusion."""
import os,sys,subprocess
from itertools import combinations
from lastgate import inputs,forms,write,run
from transfer_test import dump
from module13 import det
from verify_det13 import high_forms
from profile12 import slice12
from last_local import middle
from flint import fmpq_mpoly_ctx
if not __debug__: raise RuntimeError("enable assertions")

def sections(p=103):
    s=slice12(lambda a,*_: {4:a**2+1},87,p)
    for d in range(75,88,2):
        assert any(l.startswith(f'{d} dim_bound 0 ') for l in s.splitlines())
    v=slice12(D=87,p=p)
    assert 'codimension at most 23' in v.splitlines()[-1]
    print('second section vanishes, first section <=23 at degree 87',flush=True)
def transfer(p=103):
    path=f'tmp/r12-{p}'
    R,w,P=inputs(12,14,(1,))
    F,_,j,e,l=forms(P)
    write(path+'.in',F,w,p)
    S,w,Q=inputs(12,14,(1,),p)
    _,_,u,v,t=forms(Q)
    for col,col0 in zip((u,v,t),(j,e,l)):
        for h,h0 in zip(col,col0):
            assert S.from_dict({m:int(c.p)*pow(int(c.q),-1,p)%p for m,c in h0.to_dict().items()})==h
    dump(S,w,[det(u,v,t)],p,83,path+'.seed',1)
    z=subprocess.check_output(['tmp/rect.exe',path+'.in','6','87','1','234567',path+'.seed',path+'.bin'],text=True)
    print(z[z.find('rules'):],flush=True)
    assert all(f'saved rectangular map {i} 5469 -> 5492' in z for i in (0,3))
    v=subprocess.check_output(['tmp/rcc.exe',path+'.bin'],text=True)
    print(v,flush=True)
    assert 'full rank 5469 -> 5492' in v and 'rank 3794 left 1675 ' in v
def even_check():
    F=middle(12,selector=lambda P:forms(P)[0])
    R=F[9].context()
    T=fmpq_mpoly_ctx.get(('a','b'))
    a,b=T.gens(); z=a*0
    def restrict(f):return f.compose(a,b,z,z,z,z)
    M=[[restrict(F[i].derivative(j)) for j in range(2,6)] for i in (9,17,19,21,25)]
    K=715*a**6-4004*a**4*b+6160*a*a*b*b-2240*b**3
    assert restrict(F[18])==-a*(a*a-4*b)*K/32768
    def minor(M):
        if len(M)==1:return M[0][0]
        return sum((-1)**j*c*minor([r[:j]+r[j+1:]for r in M[1:]]) for j,c in enumerate(M[0]))
    U=V=H=z
    for ii in combinations(range(5),4):
        v=minor([M[i] for i in ii])
        H=H.gcd(v)
        U=U.gcd(v.resultant(K,1))
    for ii in combinations(range(5),3):
        for jj in combinations(range(4),3):
            v=minor([[M[i][j]for j in jj]for i in ii])
            V=V.gcd(v.compose(z,b))
    assert H==a*(a*a-4*b) and U==a**45 and V==b**4
    for h in F.values():
        q=h.compose(8*a,b,-16*a,7*b*a,z,z)
        assert not q or all(m[0]>=2 for m in q.monoms())
    print('finite even component, minor tests and infinitesimal direction checked',flush=True)

if __name__=='__main__':
    os.makedirs('tmp',exist_ok=True)
    high_forms(12)
    even_check()
    sections()
    if '--global' in sys.argv:transfer()
    else:print('full transfer omitted')
