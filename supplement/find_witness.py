"""Search for a noncollapsed point of the necessary conditions. No proof by floats."""
from hard_family import high
from flint import fmpq
import numpy as np
from scipy.optimize import root

def system(G,step):
    coeffs=[p.subs({6:fmpq(1,round(1/G))}).to_dict() for p in eq]
    keys=sorted(set().union(*coeffs))
    powers=np.array([k[:6] for k in keys],dtype=int)
    raw=np.array([[float(p.get(k,0)) for k in keys] for p in coeffs])
    scaled=raw*np.prod(step**powers,axis=1)
    mat=np.linalg.qr(scaled.T)[0].T
    # Use single-variable powers gathered by index, not division at zero.
    mx=powers.max()
    dp=np.maximum(powers-1,0)
    def solve(x):
        tab=np.multiply.accumulate(np.vstack([np.ones(6)]+[x]*mx),axis=0)
        r=tab[powers,np.arange(6)]
        dr=tab[dp,np.arange(6)]*powers
        prod=np.ones(len(r))
        for i in range(6):
            dr[:,i]*=prod
            prod*=r[:,i]
        prod=np.ones(len(r))
        for i in reversed(range(6)):
            dr[:,i]*=prod
            prod*=r[:,i]
        return mat@prod,mat@dr
    return solve

if __name__=='__main__':
    R,P,eq=high()
    rng=np.random.default_rng(42)
    for g in [1,0.1,0.01]:
        scale=np.array([1.4,1.2,1,1.1,1.4,1])*g**0.12
        f=system(g,scale)
        best=1e9
        for i in range(6):
            start=rng.normal(size=6)
            s=root(f,start,jac=True,method="lm",options={'maxiter':220,'ftol':1e-13,'xtol':1e-13})
            err=np.linalg.norm(s.fun)
            if err<best:
                best=err
                print(g,i,err,list(map(float,s.x*scale)),np.linalg.cond(s.fjac),flush=True)
            if err<1e-11:break
