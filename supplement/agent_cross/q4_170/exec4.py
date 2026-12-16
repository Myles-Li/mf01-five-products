"""Start a single low-priority local test, retaining the log for replay."""
import time,subprocess,ctypes,sys
from ctypes import wintypes
from pathlib import Path
base=Path(__file__).resolve().parent
f=ctypes.WinDLL('psapi').GetProcessMemoryInfo
f.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
mem=(ctypes.c_uint64*10)()
def job(exe,argv,name,timeout=120,limit=260):
 log=base/(name+'.log')
 with log.open('w')as out:
  p=subprocess.Popen([str(base/(exe+'.exe')),*argv],stdout=out,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
  t0=time.perf_counter();peak=0
  while p.poll()is None:
   if f(p._handle,mem,ctypes.sizeof(mem)):peak=max(peak,mem[1])
   if peak>limit*1024**2 or time.perf_counter()-t0>timeout:
    p.terminate()
    print('resource limit',flush=True)
    break
   time.sleep(.12)
  print('time',time.perf_counter()-t0,'peakMiB',peak/1024**2,'exit',p.wait(),file=out)
 print(log.read_text()[-480:],flush=True)
 return p.returncode
if __name__=='__main__':
 for val in sys.argv[1:]:
  l,t=map(int,val.split('/')) if '/'in val else (int(val),-1)
  name=f'slice{l}_{t}'
  r=job('alpha',[str(base/'high.txt'),str(base/(name+'.cert')),str(base/'goals.txt'),str(l),str(t)],name)
  if r:sys.exit(r)
