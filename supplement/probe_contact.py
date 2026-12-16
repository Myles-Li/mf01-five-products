"""Non-rigorous local search for 12/13. See contact.cpp. Single thread."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from ctypes import CDLL, c_void_p
from pathlib import Path
import numpy as np
from scipy.optimize import root
raw=CDLL(str(Path("tmp/contact.dll").resolve())).run
raw.argtypes=[c_void_p]*3
raw.restype=None
def evalraw(y):
    y=np.ascontiguousarray(y,dtype=float)
    assert y.shape==(9,)
    f=np.empty(12);J=np.empty((12,9))
    raw(y.ctypes.data,f.ctypes.data,J.ctypes.data)
    return f,J

def jet(y):
    f,J=evalraw(y)
    g=y[6]
    f=f[:9]/g
    J=J[:9]/g
    J[:,6]-=f/g
    return f,J

def solve(y,maxiter=300):
    sol=root(jet,y,method='lm',jac=True,options={'maxiter':maxiter,'ftol':1e-14,'xtol':1e-14})
    f,J=evalraw(sol.x)
    err=np.linalg.norm(sol.fun)
    return sol.x,err,np.roots(f[9:][::-1]),np.linalg.cond(J[:9])
def screen(seeds,bound=300):
    count=0;last=1
    for i,y in enumerate(seeds):
        z,r,rs,cond=solve(y,bound)
        if r<1e-8:count+=1
        if r<last or (r<1e-8 and cond<1e11):
            print(i,'err %.2g cond %.2g'%(r,cond),'w',round(z[-1],5),'rs',rs,'x',z.tolist(),flush=True)
            last=min(r,last)
        if r<1e-9 and cond<1e11 and z[-1]>0 and any(np.isreal(s) and np.real(s)>0 for s in rs):
            break
    print("small residuals",count)
if __name__=="__main__":
    seed=np.array([0.3258472450974608,-0.02671546197107445,-0.023441097456541,0.0353166291230189,0.0000796743055051203,1.4323877489094024,0.1,0,1.])
    print('known witness',evalraw(seed)[0])
    rnd=np.random.default_rng(108)
    seeds=[seed*np.r_[np.ones(8),w] for w in [1,0.1,2,-1]]
    for i in range(30):
        y=rnd.normal(size=9)
        y[6]=10**rnd.uniform(-1.7,-0.1)
        y[8]=10**rnd.uniform(-1.,0.45)
        seeds.append(y)
    screen(seeds)
