"""Regenerate the 85-weight relation certificates for b=4 and b=10."""
from check_special_w168 import here,read,check4,check10
from wfront168 import setup,dump,Path,subprocess,sys,tempfile
if not __debug__:raise RuntimeError("enable assertions")
def verify(k):
    assert k in (4,10)
    inputs,test,names=setup(k,True)
    assert len(inputs)==222
    goal=test[names.index('l2')]
    assert goal[0]==43 and len(goal[1])==1 and goal[1][0][0]==0
    with tempfile.TemporaryDirectory(dir=here)as td:
        p=Path(td)
        dump(p/'rows',inputs)
        dump(p/'goal',[goal])
        cmd=[here/'special_w168.exe',p/'rows',p/'goal','85','85',p/'actions']
        print("b =",k,"target ell^2, max weight 85",flush=True)
        z=subprocess.run(cmd,check=True,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
        A=read(p/'actions')
        assert A==read(f"special_w{k}.txt")
        (check4 if k==4 else check10)(A)
if __name__=="__main__":
    for k in ([int(x)for x in sys.argv[1:]]or[4,10]):verify(k)

