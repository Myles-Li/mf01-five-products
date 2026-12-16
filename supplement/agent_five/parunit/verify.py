"""Regenerate both halves of the exact matrix, then verify every column.
No numerical pilot, Padé reconstruction or path discovery required."""
import ctypes,os,sys,subprocess
from pathlib import Path
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError("assertions required")
os.environ['OMP_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']='1'
here=Path(__file__).resolve().parent
def run(cmd):
    print(">",*cmd,flush=True)
    subprocess.run(cmd,cwd=here,check=True,creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0))
def py(name):run([sys.executable,"-B",name])
if __name__=="__main__":
    py("../audit_parallel_line168.py")
    py("inputs.py")
    for i,j in [(0,300),(300,855)]:
        run([here/"present.exe","-1","78","2",str(i),str(j)])
    run([here/"verify.exe"])
    py("terminal.py")
    py("excepts.py")
    print("Parallel branch excluded.",flush=True)

