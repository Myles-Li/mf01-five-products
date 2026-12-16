"""Sequential low-priority single-thread search, followed by full verification."""
import sys,ctypes,time,subprocess,os
from pathlib import Path
from exec4 import job,base,f,mem
if not __debug__:raise RuntimeError('enable assertions')
os.environ['OMP_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']=os.environ['MKL_NUM_THREADS']='1'
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
def run(exe,args='',timeout=150):
 arg=args.split()
 name=exe+'_'+args.replace(' ','_')
 code=job(exe,arg,name,timeout=timeout,limit=258)
 if code:raise RuntimeError(exe+' failed')
 return (base/(name+'.log')).read_text()
def pymon(name,seconds=200):
 log=base/(name+'.log')
 with log.open('w')as out:
  p=subprocess.Popen([sys.executable,'-B',str(base/(name+'.py'))],stdout=out,stderr=subprocess.STDOUT,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
  t0=time.perf_counter();peak=0
  while p.poll()is None:
   if f(p._handle,mem,ctypes.sizeof(mem)):peak=max(peak,mem[1])
   if peak>258*1024**2 or time.perf_counter()-t0>seconds:
    p.terminate()
    break
   time.sleep(.12)
  print('time',time.perf_counter()-t0,'peakMiB',peak/1024**2,'exit',p.wait(),file=out)
 print(log.read_text()[-1800:],flush=True)
 if p.returncode:raise RuntimeError(name+' failed')
def verify():
 assert (base/'final.coeff').stat().st_size==12*29767
 out=run('checkall',timeout=1900)
 assert 'All six polynomial identities verified on 2342 columns through coefficient 29795' in out
 pymon('terminal')
def post():
 assert (base/'vseries.bin').stat().st_size==3*2046*59534
 pymon('solve',300)
 verify()
def start():
 run('present','49',300)
 s=run('trial','6 75 3')
 assert 'minor 2046 det 4 rows 122477 columns 62945 degree bound 29766' in s
 r=run('polymat',timeout=300)
 assert 'matrix 2046 x 2342 terms' in r
 run('series','250')
def series():
 run('series','59534',2300)
 post()
if __name__=='__main__':
 cmd=sys.argv[1]
 if cmd=='all':start();series()
 elif cmd=='start':start()
 elif cmd=='series':series()
 elif cmd=='post':post()
 elif cmd=='verify':verify()
 else:raise ValueError(cmd)
