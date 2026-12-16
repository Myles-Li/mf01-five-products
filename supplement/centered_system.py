"""Top coefficients prescribed at the midpoint; positions -1 and 1.
Terms p1=p3=0 only by a stated additional condition, never by translation.
"""
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,fmpq,ctx
from math import comb
from quartic28 import evaluate
from local14 import weight,mons
ctx.threads=1
W6=(9,17,18,19,21,25)
def coeffs(a,b,n):
    return [sum(comb(a-1,k-j)*comb(b-1,j)*(-1)**j for j in range(k+1)) for k in range(n+1)]
def system(a,b,skip=(1,3),prime=0):
    n=33-a-b
    weights=tuple(i for i in range(1,n+1) if i not in skip)
    names=tuple('p'+str(i) for i in weights)
    R=nmod_mpoly_ctx.get(names,prime) if prime else fmpq_mpoly_ctx.get(names)
    cf=coeffs(a,b,31)
    q=[R.constant(1)]
    P=q[:]
    for i in range(1,32):
        v=sum(q[j]*cf[i-j] for j in range(min(i,n+1)))
        if i<=n:
            y=R.constant(0) if i in skip else R.gens()[weights.index(i)]
            q.append(y*(32-i)/32-v)
            P.append(y)
        else:P.append(v*32/(32-i))
    G=sum(P[i] for i in range(1,32,2))
    F=evaluate(P)
    for f,w in zip(F+[G],W6+(n,)):assert all(weight(t,weights)<=w for t in f.monoms())
    return R,weights,F,G
def write_centered(R,w,F,prime,path):
    with open(path,'w',encoding='ascii') as stream:
        print(prime,len(F),file=stream)
        for k,f in zip(W6,F):
            d=f.to_dict()
            print(k,len(d),file=stream)
            for t,c in d.items():
                v=int(c.p)*pow(int(c.q),-1,prime)%prime
                print(*t,v,file=stream)
def full(a,b,cap):
    import subprocess
    R,w,F,G=system(a,b)
    path='tmp/cen%d-%d.txt'%(a,b)
    write_centered(R,w,F,79,path)
    out=subprocess.check_output(['tmp/cenrank.exe',path,str(len(w)),str(cap),'1',''.join(map(str,w))],text=True)
    return out
if __name__=='__main__':
    for a,b in [(13,14),(12,15),(11,16),(10,17),(12,14)]:
        R,w,F,G=system(a,b)
        print(a,b,G,F[0])

