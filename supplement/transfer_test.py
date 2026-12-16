"""Modular projection of the last-step constraint, p1=0 and equal orders 13."""
from lastgate import inputs,forms,write,run
from module13 import det
from local14 import weight
import subprocess,os
def dump(R,w,generators,p,d,path,half=2):
    with open(path,'w',encoding='ascii') as h:
        print(p,d,len(generators),file=h)
        for f in generators:
            T=f.to_dict()
            print(len(T),file=h)
            for t,c in T.items():
                l=d-weight(t,w)
                assert l>=0 and l%half==0
                print(*t,int(c),file=h)
def prepare(p=103):
    R,w,P=inputs(13,13,(1,))
    F=forms(P)[0]
    path=f'tmp/six{p}.txt'
    write(path,F,w,p,2)
    R,w,P=inputs(13,13,(1,),p)
    _,_,j,e,l=forms(P)
    p3=R.gens()[1]
    H=p3*det(j,e,l)
    gen=f'tmp/six{p}.seed'
    dump(R,w,[H],p,85,gen)
    return path,gen
def transfer(p,extra=False):
    path,gen=prepare(p)
    maps=f'tmp/six{p}.bin'
    s=subprocess.check_output(['tmp/transfer.exe',path,'6','89','2','234567',gen,maps],text=True)
    print(s[s.find('rules'):],flush=True)
    return maps
def lift(p,b=1,c=0,d=0,D=89):
    R,w,P=inputs(13,13,(1,))
    F=forms(P)[0]
    p2,p3,p4,*_=R.gens()
    F[4]=p4+b+c*p2+d*p2**2
    path=f'tmp/six{p}lift.txt'
    write(path,F,w,p,2)
    s=run(path,w,D,2)
    print(s[-815:],flush=True)
    return s
def cycle(maps,b=1,c=0,d=0,Y=(0,1,0,0),second=2):
    params=[b,c,d,*Y]
    if second is not None:params.append(second)
    out=subprocess.run(['tmp/cycle.exe',maps,*map(str,params)],capture_output=True,text=True)
    print(out.stdout,flush=True)
    return out
if __name__=='__main__':
    lift(103)
