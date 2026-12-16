"""End-to-end verification of the degree <=1 branch. See LINEAR168.md."""
from pathlib import Path
import subprocess,os,sys,tempfile
from linear168 import lower_input
from linear168_actions import actions,endpoint
if not __debug__:raise RuntimeError('enable assertions')
def replay(exe):
    with tempfile.TemporaryDirectory(dir='tmp',prefix='lin168_')as td:
        prefix=Path(td)
        src=Path(lower_input())
        header,*body=src.read_text().splitlines()
        assert header=='13 11'
        zero=prefix/'zero.in'
        zero.write_text('\n'.join(['13 12',*body,'1 1','0 0 0 0 0 0 0 0 1'])+'\n',encoding='ascii')
        def run(source,D,order,out):
            args=[exe,source,'8',str(D),'1','234457dj',str(len(order)),'uv:'+order,out]
            z=subprocess.run(args,capture_output=True,text=True,check=True,
                 creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
            for line in z.stdout.splitlines():
                if line.startswith(('pass','unit','variable','weight',str(D)+' ')):print(line,flush=True)
            return z.stdout.splitlines()[-1]
        assert run(zero,43,'860',prefix/'zero.rel')=='variable 6 unit at weight 35'
        path=prefix/'rules.rel'
        assert run(src,44,'866760',path).endswith('codimension at most 537')
        B,M=actions(path)
        assert len(B)==537
        endpoint(B,M)
        print('Verified: neither zero nor linear L in this chart.',flush=True)
if __name__=='__main__':
    if os.name=='nt':
        import ctypes
        from ctypes import wintypes
        k=ctypes.windll.kernel32
        k.GetCurrentProcess.restype=wintypes.HANDLE
        k.SetPriorityClass.argtypes=(wintypes.HANDLE,wintypes.DWORD)
        k.SetPriorityClass(k.GetCurrentProcess(),0x4000)
    replay(sys.argv[1] if len(sys.argv)>1 else 'tmp/ex168.exe')
