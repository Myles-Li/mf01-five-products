"""Seven exceptional sections in the parallel branch. Required exe is built
with EXPORT_LINEAR168, see PARALLEL168_UNIT.md. Only units a,v,g cancelled.
"""
import sys,os,tempfile,subprocess,ctypes
from pathlib import Path
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('enable assertions')
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from parallel_line168 import raw,ws,write13,nmod_mpoly_ctx

def check_5(file):
    # Every coordinate directly equals a multiple of the right power of a.
    values={1<<(7*(6-i)):(w,x)for i,(w,x)in enumerate(zip(ws[1:],[7,3,6,8,8,11,7]))}
    with file.open()as src:
        for d in range(61):
            assert list(map(int,next(src).split()))==[d,1,int(d in ws[1:])]
            assert int(next(src))==d<<49
            if d in ws[1:]:
                key,n,x=map(int,next(src).split())
                assert n==1 and values.pop(key)==(d,x)
        assert not values and not src.read().strip()
    H=[1,1,5,7,3,6,8]
    v,u,g=8,11,7
    W=[sum(H[i-j]*H[j]for j in range(i+1))%13 for i in range(7)]+[v]
    residual=(g**13-sum(x**13*u**(19-i)for i,x in enumerate(W)))%13
    print("b=5 candidate, W =",W,"endpoint residual",residual,flush=True)
    assert residual==7

def check(k,exe):
    R,F,j,e,q,A,B,C=raw()
    T=nmod_mpoly_ctx.get(tuple("acdfhvug"),13)
    a,c,d,f,h,v,u,g=T.gens()
    S=[p.compose(a,k*a*a,c,d,f,h,v,u,g)for p in F+[A,B]]
    assert ws==(1,3,4,5,6,7,13,19) and len(S)==8
    with tempfile.TemporaryDirectory(dir=here)as td:
        path=Path(td)
        write13(str(path/"in.txt"),S,ws)
        cmd=[exe,path/"in.txt","7","60","1","34567dj","5","uv:57570",path/"out.txt"]
        out=subprocess.run(cmd,capture_output=True,text=True,check=True,
                           creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0))
        lines=out.stdout.splitlines()
        print(k,lines[-1],flush=True)
        if k==5:
            assert lines[-1].endswith("codimension at most 1")
            check_5(path/"out.txt")
        else:
            assert lines[-1]=="variable 7 unit at weight "+("38"if k in (2,6)else"19")
if __name__=="__main__":
    exe=Path(sys.argv[1])if len(sys.argv)>1 else here.parent/"parexp.exe"
    for k in [0,2,5,6,9,10,11]:check(k,exe)

