"""Sequential, monitored low-priority 180 runs. Never run the projection sweep on more than one core."""
from makecompact import base,src,execute
import os,ctypes,subprocess,sys,time
from ctypes import wintypes
if not __debug__:raise RuntimeError('enable assertions')
def solve():
    f=ctypes.WinDLL('psapi').GetProcessMemoryInfo
    f.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
    mem=(ctypes.c_uint64*10)()
    log=base/'solve180.log'
    with log.open('w')as out:
        h=subprocess.Popen([sys.executable,'-B',str(base/'solve180.py')],stdout=out,stderr=subprocess.STDOUT,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        start=time.perf_counter();peak=0
        while h.poll()is None:
            if f(h._handle,mem,ctypes.sizeof(mem)):peak=max(peak,mem[1])
            if peak>260*1024**2 or time.perf_counter()-start>300:
                h.terminate()
                break
            time.sleep(.1)
        print('time',time.perf_counter()-start,'peakMiB',peak/1024**2,'exit',h.wait(),file=out)
    print(log.read_text()[-1100:],flush=True)
    if h.returncode:raise RuntimeError('solve failed')
def report():
    n=1946;terms=53294
    assert (base/'vseries.bin').stat().st_size==3*n*terms
    print('Series completed and size matches',flush=True)
    solve()
    assert (base/'final.coeff').stat().st_size==12*26647
    execute('all180',limit=260,seconds=1900)
if __name__=='__main__':
    if sys.argv[1:]==['all']:
        execute('series180','53294',limit=260,seconds=2100)
        report()
    elif sys.argv[1:]==['post']:report()
    elif sys.argv[1:]==['verify']:execute('all180',limit=260,seconds=1900)
    elif sys.argv[1:]==['solve']:solve()
    else:raise ValueError('choose all, post, verify, solve')
