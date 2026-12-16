"""Rank pilots at fixed b for the eleven-column module. No elimination claim."""
from wmodule168_rows import *
import tempfile

def setup(k,extras):
    R,F,j,e,q,D,*_=raw()
    H,sh,rows=build(False,True)
    assert sh==SHIFT
    vals=(I,k*I,c,d,f,h,v,u,O)
    def value(x):
        return x.compose(*vals)
    S=[(deg(p),value(p))for p in H]
    if extras:S.append((56,det([list(map(value,col))for col in secants()])))
    def present(row):
        wt=max(deg(x)+y for y,x in zip(SHIFT,row)if x)
        return wt,[(j,value(x))for j,x in enumerate(row)if x]
    inputs=[(d+w,[(j,x)])for d,x in S for j,w in enumerate(SHIFT)]
    inputs.extend(present(row)for row in rows)
    g=-value(F[3])
    ell=value(columns(True)[3][20])
    A=value(D)
    tests=[]
    names=[]
    for name,x,k in [('g',g,0),('g2',g**2,0),('vg2',v*g**2,0),('v2g2',v**2*g**2,0),
                    ('l',ell,0),('lg',ell*g,0),('l2',ell**2,0),('A',A,0),('Ag',A*g,0),
                    ('lv',ell*v,0),('lv2',ell*v*v,0),('Av',A*v,0),('Av2',A*v*v,0),
                    ('glW',ell*g,10),('g2W',g*g,10)]:
        names.append(name)
        d0=max(degree(m)for m in x.monoms())
        tests.append((d0+SHIFT[k],[(k,x)]))
    for j,name in [(0,'I'),(1,'p'),(5,'r'),(6,'rp'),(10,'z')]:
        for fac,tail in [(I,''),(g,'g'),(ell,'l')]:
            for k in (0,1,2):
                if not tail and j==0:continue
                if tail and j==0 and (tail=='l'or not k):continue
                x=fac*v**k
                names.append(name+tail+(('v'+str(k))if k else ''))
                tests.append((max(degree(m)for m in x.monoms())+SHIFT[j],[(j,x)]))
    for j,name in [(0,'I'),(1,'p'),(5,'r'),(6,'rp'),(10,'z')]:
        for fac,tail in [(u,'u'),(u*v,'uv'),(u*g,'ug')]:
            names.append(name+tail)
            tests.append((max(degree(m)for m in fac.monoms())+SHIFT[j],[(j,fac)]))
    assert 7*len(tests)<512
    return inputs,tests,names

def dump(path,eq):
    with path.open('w')as out:
        print(13,len(eq),file=out)
        for d,L in eq:
            n=sum(len(x)for k,x in L)
            assert n>0
            print(d,n,file=out)
            for k,x in L:
                for m,r in x.terms():
                    assert degree(m)+SHIFT[k]<=d
                    print(k,*m,int(r),file=out)
def run(k,D,extras=True):
    inp,tests,names=setup(k,extras)
    print('b',k,'D',D,'extra',extras,'labels',names,flush=True)
    with tempfile.TemporaryDirectory(dir=HERE)as td:
        p=Path(td)
        dump(p/'in.dat',inp);dump(p/'test.dat',tests)
        z=subprocess.run([HERE/'wfront168.exe',p/'in.dat',p/'test.dat',str(D)],
                         text=True,capture_output=True,
                         creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
        print(z.stdout,flush=True)
        if z.returncode:
            print(z.stderr,flush=True)
            raise RuntimeError(z.returncode)
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),"--nosec"not in sys.argv)

