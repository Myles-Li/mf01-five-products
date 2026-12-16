"""Second normalization at infinity for (13,13), v=x^25 coefficient nonzero."""
from pathlib import Path
import os,ctypes,sys,subprocess
if not __debug__:raise RuntimeError('assertions required')
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from lastgate import forms,nmod_mpoly_ctx
from flint import nmod_mat,nmod_poly
def data(mode):
    fixed=mode.startswith('t')
    indices={'a0':(2,3,4,5,6,7),'all':(1,2,3,4,5,6,7),'ab0':(3,4,5,6,7),'b0':(1,3,4,5,6,7)}['b0' if fixed else mode]
    t=nmod_mpoly_ctx.get(tuple('abcdefv'[i-1] for i in indices),13)
    X=t.gens()
    I=X[0]**0;O=I*0
    P=[I]+[dict(zip(indices,X)).get(i,O) for i in range(1,32)]
    if fixed:
        value=int(mode[1:]);assert 0<=value<13
        P[2]=value*X[0]**2
    F,L,j,e,q=forms(P)
    return t,indices,F,j,e,q
def image(mode,k,D,addgamma=0):
    t,indices,F,j,e,q=data(mode)
    X=t.gens()
    equations=[(i,f) for i,f in F.items() if i!=19 or addgamma]
    name=here/('v169_'+mode+('_gamma' if addgamma else '')+str(k))
    with name.with_suffix('.polys').open('w') as f:
        print(13,len(equations),file=f)
        for w,h in equations:
            print(w,len(h),file=f)
            for m,c in h.to_dict().items():
                assert sum(i*j for i,j in zip(m,indices))==w
                print(*m[1:],int(c),file=f)
    name.with_suffix('.seed').write_text(f'13 {7*k} 1\n'+'0 '*(len(indices)-1)+f'{k} 1\n',encoding='ascii')
    with name.with_suffix('.log').open('w') as f:
        subprocess.run([str(here.parent/'tmp/image13.exe'),str(name.with_suffix('.polys')),
          str(len(indices)-1),str(D),str(indices[0]),''.join(map(str,indices[1:])),
          str(name.with_suffix('.seed')),str(name.with_suffix('.rel'))],
          stdout=f,check=True,cwd=here,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
    print('\n'.join(name.with_suffix('.log').read_text().splitlines()[-8:]),flush=True)
if __name__=='__main__':
    image(sys.argv[1],*map(int,sys.argv[2:]))
