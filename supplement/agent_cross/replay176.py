"""Run one low-load projection with working-set and runtime bounds."""
import sys,subprocess,ctypes,time
from ctypes import wintypes
from pathlib import Path
base=Path(__file__).resolve().parent
f=ctypes.WinDLL('psapi').GetProcessMemoryInfo
f.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
mem=(ctypes.c_uint64*10)()
key=sys.argv[1]if len(sys.argv)>1 else 'proj7'
with (base/(key+'.log')).open('w')as out:
 p=subprocess.Popen([str(base/'layer176.exe'),str(base/(key+'.txt')),str(base/(key+'.cert')),'h'],stdout=out,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
 start=time.perf_counter();peak=0
 while p.poll()is None:
  if f(p._handle,mem,ctypes.sizeof(mem)):peak=max(peak,mem[1])
  if peak>145*1024**2 or time.perf_counter()-start>70:
   p.terminate()
   print('limit')
   break
  time.sleep(.09)
print('time',time.perf_counter()-start,'peakMiB',peak/1024**2,'exit',p.wait())
print((base/(key+'.log')).read_text()[-1220:])
