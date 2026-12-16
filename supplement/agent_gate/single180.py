"""Check the single g H_5 = 1 chart in characteristic 13, only k=1."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,root,write13,wt
if not __debug__:raise RuntimeError("enable assertions")

def check(run=False):
    T,F,L,J,E,q,P=data_gen(1)
    H=root(P,16)
    assert H[5].derivative(5)==T.constant(7)
    assert H[5].derivative(6)==T.constant(0)
    path=here/'k1h5.txt'
    old=path.read_bytes() if path.exists() else None
    write13(str(path),list(F.values())+[H[5]],wt)
    assert old is None or old==path.read_bytes()
    for exe,filename in (("down13","k1h5.log"),("downcross13","k1h5cross.log")):
        log=here/filename
        if run:
            out=subprocess.check_output([str(here.parent/'tmp'/(exe+'.exe')),str(path),'6','42','1','123456','7','eg:0605600'],text=True,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
            log.write_text(out,encoding="ascii")
        lines=log.read_text(encoding="ascii").splitlines()
        assert lines[-2:] == ['pass 0 new 1909 terms 2441596 first 10','variable 6 unit at weight 12']
        print(exe,lines[-1])

if __name__=="__main__":check(sys.argv[1:]==["run"])
