"""Regenerate the b=1 calculation. Build tmp/bex168.exe as in B168.md."""
import subprocess,sys,os
from pathlib import Path
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
if os.name=="nt":
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
from fixed_b168_phi import allrows,write13,weights
from verify_b168 import verify
def check():
    F=allrows(extra=False)
    assert len(F)==18 and len(F[-1])==96
    src='tmp/bphi.in'
    rel='tmp/bphi.rel'
    write13(src,F,weights)
    exe=sys.argv[1] if len(sys.argv)>1 else 'tmp/bex168.exe'
    proc=subprocess.run([exe,src,'6','275','1','34567d','2','uv:00',rel],
        capture_output=True,text=True,check=True)
    print('\n'.join(l for l in proc.stdout.splitlines() if l.startswith(('input','pass','weight'))))
    assert 'pass 1 new 0 terms 0 first 275' in proc.stdout
    verify(rel)
if __name__=='__main__':check()
