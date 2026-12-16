"""Rebuild the x^25 exceptional chart without using the stored .bin files.
MSVC developer prompt x64. Keep assertions. Outputs only a log on stdout.
"""
from pathlib import Path
import tempfile,subprocess,os,shutil,sys
if not __debug__:raise RuntimeError("keep assertions")
root=Path(__file__).resolve().parent
home=root/'agent_gate'
def launch(cmd,cwd):
    print('running',*cmd,flush=True)
    subprocess.run(cmd,check=True,cwd=cwd,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
def main():
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    def py(name,cwd=root):
        launch([sys.executable,'-B',cwd/'agent_gate'/name],cwd)
    with tempfile.TemporaryDirectory(prefix='v169_review_',dir=root/'tmp')as folder:
        cwd=Path(folder);temp=cwd/'agent_gate'
        temp.mkdir()
        (cwd/'tmp').mkdir()
        for name in ('relative169.txt','det169.txt','targets169.txt','path169_151_6.txt','final169.coeff','layoutv169.py','verify_a0_169.py','fixed169.py','v169.py'):
            shutil.copyfile(home/name,temp/name)
        os.environ['PYTHONPATH']=str(root)+os.pathsep+os.environ.get('PYTHONPATH','')
        def build(path,out,*defs):
            dst=cwd/(out+'.exe')
            launch(['cl.exe','/nologo','/O2','/EHsc','/std:c++17','/arch:AVX2','/D_CRT_SECURE_NO_WARNINGS',*defs,'/Fe:'+str(dst),str(path)],cwd)
            return dst
        # Recompute the special charts with ordinary integer loops.
        build(root/'border_rank.cpp','tmp/image13','/DFROBENIUS','/DIMAGE_IDEAL','/DPLAIN')
        launch([sys.executable,'-B',temp/'v169.py','a0','5','100'],cwd)
        py('verify_a0_169.py',cwd)
        py('fixed169.py',cwd)
        for tag in ('a05','t08','t28','t108'):
            name=f'v169_{tag}.rel'
            assert (home/name).read_bytes().split()==(temp/name).read_bytes().split()
        print('same relative relations for all four special charts',flush=True)
        py('auditv169.py')
        for file in ('present169','poly169','all169'):
            if file=='all169':py('layoutv169.py',cwd)
            exe=build(home/(file+'.cpp'),file)
            launch([exe]+(['82'] if file=='present169' else []),cwd)
        py('checkv169.py')
        py('conclude169.py')
        print('All V169 checks passed',flush=True)
if __name__=='__main__':main()
