"""Compile the 180 projection from the team's shared relative algebra implementation."""
from pathlib import Path
import os,subprocess,sys,ctypes,time
from ctypes import wintypes
base=Path(__file__).resolve().parent
src=base.parent/'agent_cross'/'q4'
if not __debug__:raise RuntimeError('enable assertions')
def prepare():
    for name,new in [('present','present180'),('trial','trial180'),('polymat','poly180')]:
        s=(src/(name+'.cpp')).read_text(encoding='utf8')
        s=s.replace('agent_cross/q4/','agent_gate/').replace('#include "present.cpp"','#include "present180.cpp"')
        if name=='polymat':
            s=s.replace('v.size()==2098','v.size()==1946')
        (base/(new+'.cpp')).write_text(s,encoding='utf8')
def execute(name,*args,limit=148,seconds=45):
    log=base/(name+'_'+'_'.join(map(str,args))+'.log')
    f=ctypes.WinDLL('psapi').GetProcessMemoryInfo
    f.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
    mem=(ctypes.c_uint64*10)()
    with log.open('w')as out:
        proc=subprocess.Popen([str(base/(name+'.exe')),*map(str,args)],cwd=base.parent,stdout=out,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        t=time.perf_counter();peak=0
        while proc.poll()is None:
            if f(proc._handle,mem,ctypes.sizeof(mem)):peak=max(peak,mem[1])
            if peak>limit*1024**2 or time.perf_counter()-t>seconds:
                proc.terminate()
                break
            time.sleep(.15)
        print('time',time.perf_counter()-t,'peakMiB',peak/1024**2,'exit',proc.wait(),file=out)
    print(log.read_text()[-500:],flush=True)
    if proc.returncode:raise RuntimeError('job not completed')
if __name__=='__main__':
    if sys.argv[1:]==['prepare']:prepare()
    else:execute(*sys.argv[1:])
