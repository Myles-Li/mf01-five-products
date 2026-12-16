"""Samples on disjoint Frobenius pairs in F13[sqrt(2)], scalar branch."""
from pathlib import Path
import subprocess,sys,os,hashlib
from time import perf_counter
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
base=Path('tmp/nonpar')
def sample(exe='tmp/feval.exe',plan='plan2.txt'):
    target=base/'pairs'
    target.mkdir(exist_ok=True)
    D,m,n,k=map(int,(base/plan).read_text().splitlines()[0].split())
    assert (D,m,n,k)==(166,3026,1995,134)
    times=perf_counter()
    for q in list(range(13,55))+[2,67]:
        file=target/('pair%d.dat'%q)
        p=subprocess.run([exe,base/plan,base/'symbol.dat',base/'base.dat',str(q),file],capture_output=True,text=True)
        if p.returncode:
            print(p.stdout,p.stderr);raise RuntimeError(q)
        assert file.stat().st_size==2*(n+7)*m
        print(q,hashlib.sha256(file.read_bytes()).hexdigest(),round(perf_counter()-times,3),flush=True)
if __name__=='__main__':sample(*sys.argv[1:])
