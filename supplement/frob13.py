"""Frobenius at the balanced endpoint pair and its 13,14 subcase."""
from lastgate import forms,nmod_mpoly_ctx,run
from functools import lru_cache
from itertools import product
from pathlib import Path
@lru_cache(None)
def high():
    R=nmod_mpoly_ctx.get(tuple('abcdef'),13)
    m=list(R.gens());o=0*m[0]
    P=[o+1,*m]+[o]*25
    F,L,J,E,A=forms(P)
    return R,F,L,J,E,A
def write13(f,F,w):
    with open(f,'w') as out:
        print(13,len(F),file=out)
        for g in F:
            k=sum(x*y for x,y in zip(w,g.monoms()[0]))
            print(k,len(g),file=out)
            for m,c in g.to_dict().items():
                assert sum(x*y for x,y in zip(w,m))==k
                print(*m[1:],int(c),file=out)
def rank(F,w,D=70,tag='frob13'):
    f='tmp/'+tag+'.txt'
    write13(f,F,w)
    s=run(f,w[1:],D,w[0],exe='frobrank')
    return [int(q.split()[2]) for q in s.splitlines() if 'dim_bound' in q]
def space(extra=(),drop=(19,),D=68):
    R,F,*_=high()
    return rank([f for k,f in F.items()if k not in drop]+list(extra),range(1,7),D)
if __name__=='__main__':
    R,F,*_=high()
    a,b,c,d,e,f=R.gens()
    for E in [(d-b*b,), (a,), (a,b,), (b,d,)]:
        print(E,space(E,D=74)[40:],flush=True)

def image_input(F,v,w,D,tag):
    import subprocess
    root='tmp/'+tag
    write13(root+'.polys',F,w)
    with open(root+'.seed','w')as f:
        deg=sum(a*b for a,b in zip(v.monoms()[0],w))
        print(13,deg,len(v),file=f)
        for m,t in v.to_dict().items():print(*m,int(t),file=f)
    with open(root+'.log','w')as f:
        exe='tmp/imdepress.exe' if 13 in w else 'tmp/image13.exe'
        subprocess.run([exe,root+'.polys',str(len(w)-1),str(D),str(w[0]),''.join('d' if u==13 else str(u) for u in w[1:]),root+'.seed',root+'.rel'],stdout=f,check=True)
    print('\n'.join(Path(root+'.log').read_text().splitlines()[-12:]),flush=True)
def run_image(k,D=83):
    R,F,*_=high()
    image_input([f for j,f in F.items()if j!=19],F[19]**k,range(1,7),D,'gamma'+str(k))

wd=(2,3,4,5,6,13)
@lru_cache(None)
def depressed():
    R=nmod_mpoly_ctx.get(('b','c','d','e','f','u'),13)
    b,c,d,e,f,u=R.gens();o=0*b;one=o+1
    m=[one,o,b,c,d,e,f]
    P=m+[o]*6+[-2*u*v for v in m]+[o]*12
    F,L,j,E,Q=forms(P)
    return R,F,L,j,E,Q
def dep_image(k=3,D=110):
    R,F,*_=depressed()
    image_input([f for j,f in F.items()if j!=19],F[19]**k,wd,D,'depr'+str(k))
