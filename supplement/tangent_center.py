"""Initial forms and first four obstructions at the finite centre."""
from local12six import *
from boundary12 import obstruction
from lastgate import run
def dims(F,w=W,D=53,p=103,tag='tanc'):
    path=f'tmp/{tag}.txt'
    with open(path,'w')as out:
        print(p,len(F),file=out)
        for f in F:
            H=f.to_dict()
            k=weight(next(iter(H)),w)
            print(k,len(H),file=out)
            for m,c in H.items():
                assert weight(m,w)==k
                print(*m[1:],int(c.p)*pow(int(c.q),-1,p)%p,file=out)
    return [int(q.split()[2])for q in run(path,w[1:],D,w[0],exe='extended').splitlines()if 'dim_bound'in q]
if __name__=='__main__':
    H,L,I=obstruction(reduced(12))
    a,b,e,c,v=H[0].context().gens()
    for extra in [[],[a],[a,b],[a,b,e],[a,c]]:
        print(extra,dims(H+L+extra)[28:])
