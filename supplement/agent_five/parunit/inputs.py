"""Input for relative weighted elimination, b as parameter.  All paths in parunit."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from parallel_line168 import mats,raw,det,indices,secants,deg
from itertools import combinations
if not __debug__:raise RuntimeError('enable assertions')
wt=(3,4,5,6,7,13)
def equations():
    R,F,j,e,q,A,B,C=raw()
    M=mats()
    a,b,c,d,f,h,v,u,g=R.gens()
    S=F[:3]+F[4:]+[A,B]
    S.extend(det([M[i] for i in idx])for idx in indices)
    S.append(C)
    gamma=-F[3].subs({"g":0})
    assert F[3]==g-gamma
    return R,S,gamma
def write(path,S):
    with open(path,'w')as out:
        print(len(S),file=out)
        for p in S:
            k=deg(p)
            print(k,len(p),file=out)
            for m,r in p.to_dict().items():
                assert m[8]==0 and m[0]+2*m[1]+sum(x*y for x,y in zip(wt,m[2:]))==k
                print(*m[2:8],m[1],int(r),file=out)
def generate():
    R,S,gamma=equations()
    a,b,c,d,f,h,v,u,g=R.gens()
    print("equations",sum(map(len,S)),[deg(p)for p in S])
    write(here/"input.dat",S)
    write(here/"gamma.dat",[gamma,gamma*v,gamma*gamma,gamma*v*v,gamma*u])
if __name__=="__main__":
    generate()
