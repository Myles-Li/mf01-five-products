"""Prepare the finite-centre local quotient over F_p; independent action checks."""
from local_actions import main_inputs,extra_inputs,powers,W
import subprocess
def encode(m):
    return sum(a<<(7*i)for i,a in enumerate(powers(m)))
def save(fname,p,H):
    with open(fname,'w')as f:
        print(p,len(H),file=f)
        print(*W,file=f)
        for h in H:
            print(len(h),file=f)
            for m,c in h.items():
                print(encode(m),int(c.p)*pow(int(c.q),-1,p)%p,file=f)
def build(D,p,tag='fc'):
    f0=f'tmp/{tag}-{p}-{D}'
    F=main_inputs()
    save(f0+'.in',p,F)
    r=subprocess.run(['tmp/centerops.exe',f0+'.in',str(D),f0+'.out'],capture_output=True,text=True)
    print(r.stdout,r.stderr,flush=True)
    r.check_returncode()
    return f0
def audit(D,p,tag='fc'):
    from local12six import source
    f0=f'tmp/{tag}-{p}-{D}'
    H=[{(m[0]+sum(x<<(6*i)for i,x in enumerate(m)if i)):v for m,v in f.to_dict().items()}for f in source().values()]
    save(f0+'.orig',p,H+extra_inputs())
    s=subprocess.check_output(['tmp/centercert.exe',f0+'.out',f0+'.orig',str(D)],text=True)
    print(s,flush=True)
    return s
if __name__=='__main__':build(48,103);audit(48,103)
