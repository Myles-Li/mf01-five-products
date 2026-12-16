"""Replay the search for the isolated T parameters of the 170 score."""
from pathlib import Path
import sys,os,subprocess,time
T0={i:((19,-1,0)if i in (0,2)else (23,-1,0)if i==10 else (16,1,1)if i==8 else (16,-1,0))for i in range(13)}
def run(t,cap=85):
 path=Path('tmp')/f'fix170_{t}'
 args=['tmp/fixed_t27.exe','agent_cross/q4_170',str(t),str(cap),'5',*map(str,T0[t]),str(path)+'.cert']
 start=time.perf_counter()
 peak=0
 opt={}
 if os.name=='nt':
  import ctypes
  from ctypes import wintypes
  memory=ctypes.WinDLL('psapi').GetProcessMemoryInfo
  memory.argtypes=[wintypes.HANDLE,ctypes.c_void_p,wintypes.DWORD]
  mem=(ctypes.c_uint64*10)()
  opt['creationflags']=subprocess.BELOW_NORMAL_PRIORITY_CLASS
 with open(str(path)+'.log','w')as file:
  p=subprocess.Popen(args,stdout=file,**opt)
  while p.poll() is None:
   if os.name=='nt' and memory(p._handle,mem,ctypes.sizeof(mem)):
    peak=max(peak,mem[1])
   if peak>235*1024**2 or time.perf_counter()-start>300:
    p.terminate();break
   time.sleep(.15)
  print('seconds',round(time.perf_counter()-start,2),'peak MiB',peak/1024**2,'exit',p.wait(),file=file)
 print(t,Path(str(path)+'.log').read_text()[-200:],flush=True)
 assert p.returncode==0
if __name__=='__main__':
 for t in map(int,sys.argv[1:]or T0):run(t)

