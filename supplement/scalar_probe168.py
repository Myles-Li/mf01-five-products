"""Run the independent probing and exact identity search in a low priority process."""
from pathlib import Path
import os,subprocess,sys
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x4000)
program=Path('agent_cross/accelerate168')
base=Path('tmp/nonpar')
meta=base/'scalar.meta'
matrix=base/'scalar.bin'
trace=base/'scalar.trace'
initial=base/'initial.coeff'
exe=program/'rsolve.exe'
def launch(args,tag,check=True):
    with (base/(tag+'.log')).open('w')as log:
        proc=subprocess.run(args,stdout=log,stderr=subprocess.STDOUT)
    print(tag,proc.returncode,flush=True)
    if check:proc.check_returncode()
    return proc.returncode
def probe(n):
    launch([exe,'probe',meta,matrix,trace,str(n),'-111','-222'],'probe'+str(n))
    return launch([sys.executable,'-B',program/'reconstruct.py',meta,initial,trace],'recover'+str(n),False)
def search():
    for t in (65536,95000,112660):
        rc=probe(t)
        if rc==0:
            launch([sys.executable,'-B','terminal168.py',initial,'2'],'guess')
            return
        if rc!=2:raise RuntimeError(rc)
    raise RuntimeError('No candidate')
if __name__=='__main__':search()
