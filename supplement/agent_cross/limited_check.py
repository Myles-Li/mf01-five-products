import os,sys,time,subprocess,ctypes
from pathlib import Path
from ctypes import wintypes
def check_cpu(args):
    name,preset,k,opts,secs,*other=args
    cap=int(other[0]) if other else 183
    path=Path('agent_cross')/(name+'.txt')
    log=Path('agent_cross')/(name+'_'+preset+k+opts+'.log')
    f=ctypes.WinDLL('psapi').GetProcessMemoryInfo;f.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
    mem=(ctypes.c_uint64*10)()
    start=time.perf_counter();worst=0
    with log.open('w')as out:
        p=subprocess.Popen(['tmp/'+preset+'.exe',str(path),'6',k,'1','123456',str(len(opts)),'eg:'+opts],stdout=out)
        while p.poll() is None:
            assert f(p._handle,mem,ctypes.sizeof(mem))
            worst=max(worst,mem[1])
            if worst>cap*1024**2 or time.perf_counter()-start>int(secs):
                p.terminate();print('resource stop',flush=True)
                break
            time.sleep(.08)
    print('time',time.perf_counter()-start,'peakMiB',worst/1024**2,'exit',p.wait())
    print(log.read_text()[-1200:])
if __name__=='__main__':check_cpu(sys.argv[1:])
