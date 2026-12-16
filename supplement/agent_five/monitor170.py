import time,subprocess,ctypes,sys
from ctypes import wintypes
from pathlib import Path
base=Path(__file__).resolve().parent
f=ctypes.WinDLL('psapi').GetProcessMemoryInfo
f.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
mem=(ctypes.c_uint64*10)()
exe=sys.argv[1]
argv=sys.argv[2:]
log=base/('global_'+exe+'_'+'_'.join(Path(arg).name for arg in argv[:2])+'.log')
with log.open('w')as out:
 p=subprocess.Popen([str(base/(exe+'.exe')),*argv],stdout=out,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
 t0=time.perf_counter();peak=0
 while p.poll()is None:
  if f(p._handle,mem,ctypes.sizeof(mem)):peak=max(peak,mem[1])
  if peak>430*1024**2 or time.perf_counter()-t0>2200:
   p.terminate()
   print('resource limit')
   break
  time.sleep(.12)
 print('time',time.perf_counter()-t0,'peakMiB',peak/1024**2,'exit',p.wait(),file=out)
print(log.read_text()[-1800:])
sys.exit(p.returncode)

