"""Independent low order coefficient checks on k=1. Fixed z,a,b,H4,g."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,root,write13,wt
if not __debug__:raise RuntimeError("enable assertions")

def cleared():
    T,F,L,J,E,q,P=data_gen(1)
    H=root(P,16)
    z,a,b,c,d,e,g=T.gens()
    d0=d+(d-H[4])/7
    def sub(f):return f.compose(z,a,b,c,d0,e,g)
    U=F[9].derivative(5)
    N=-sub(F[9]-U*e)
    U=sub(U)
    assert U.derivative(3)==z+4*a and sub(F[9])==U*e-N
    assert N.degrees()[3]==3
    def clear(f,n):
        p=sub(f)
        assert p.degrees()[5]==n
        return sum(T.from_dict({m[:5]+(0,m[6]):x for m,x in p.to_dict().items()if m[5]==i})*N**i*U**(n-i) for i in range(n+1))
    def coef(f,j):
        return T.from_dict({m[:3]+(0,)+m[4:]:x for m,x in f.to_dict().items()if m[3]==j})
    r=[clear(F[i],j)for i,j in zip([17,18,19,21,25],[3,3,3,4,5],strict=True)]
    assert [f.degrees()[3]for f in r]==[9,10,10,12,15]
    assert coef(N,3)==T.constant(6)
    assert coef(r[0],9)==4*(z*a+5*a**2-b)
    assert coef(r[1],10)==T.constant(9)
    assert coef(r[4],15)==T.constant(11)
    return T,F,U,N,r

def check(run):
    T,F,U,N,r=cleared()
    path=here/'k1he.txt'
    old=path.read_bytes() if path.exists()else None
    write13(str(path),list(F.values())+[F[9].derivative(5)],wt)
    assert old is None or old==path.read_bytes()
    for exe,filename in (("down13","k1he.log"),("downcross13","k1hecross.log")):
        log=here/filename
        if run:
            out=subprocess.check_output([str(here.parent/'tmp'/(exe+'.exe')),str(path),'6','41','1','123456','7','eg:0605600'],text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
            log.write_text(out,encoding="ascii")
        lines=log.read_text(encoding="ascii").splitlines()
        assert [l.split()[3] for l in lines if l.startswith('pass ')]==['46','49','1797']
        assert lines[-1]=='zero monomial exponents z,e,g 8 0 1'
        print(exe,lines[-1])
if __name__=="__main__":check(sys.argv[1:]==["run"])
