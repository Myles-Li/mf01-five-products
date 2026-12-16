"""Same 17 scalar equations, extra F13 parameter checks."""
from fixed_b168_extra import augmented,write13,weights
from pathlib import Path
import os,sys,subprocess
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
def check(b,exe='tmp/ssmall.exe'):
    R,F,(g,*_)=augmented(b)
    v=R.gens()[5]
    base=Path("tmp/nonpar")
    src=base/f"sm{b}.in";tgt=base/f"sm{b}goal.in"
    write13(src,F,weights);write13(tgt,[g**4*v**4],weights)
    with (base/f"sm{b}.log").open('w')as f:
        p=subprocess.run([exe,src,tgt,'166',str(b),base/f"sm{b}.out"],stdout=f)
    print(b,p.returncode,(base/f"sm{b}.log").read_text().splitlines()[-2:],flush=True)
    p.check_returncode()
    assert (base/f"sm{b}.out").read_text().split()==Path(f"scalar168/sm{b}.out").read_text().split()
if __name__=='__main__':
    for b in (4,10):check(b,*sys.argv[1:])
