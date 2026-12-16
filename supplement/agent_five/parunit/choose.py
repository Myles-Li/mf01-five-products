"""Find missing directions over F13[b] at s=b-2 by first-order lifting."""
from pathlib import Path
import os,ctypes
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
os.environ['OMP_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from flint import nmod_mat,ctx
from math import comb
if not __debug__:raise RuntimeError('assertions required')
ctx.threads=1
here=Path(__file__).resolve().parent

def readmat(t=2):
    M=np.zeros((t,777,855),dtype=np.int32)
    for first,last in [(0,300),(300,855)]:
        def line():
            w,count=ints(2)
            a=np.fromfile(f,np.uint8,count)
            return w,a
        def put(x,w,r):
            for k in range(w//2+1):
                l=max(0,min(int(dim[w-2*k]),last)-first)
                c=r[:l].astype(np.int32)
                r=r[(l+15)//16*16:]
                for j in range(min(k+1,t)):
                    x[j,first:first+l]+=(comb(k,j)*2**(k-j)%13)*c
            assert not len(r)
        with (here/('mat%d.bin'%first)).open('rb')as f:
            def ints(n=1):return np.fromfile(f,np.int32,n)
            assert ints(6).tolist()==[78,2,855,770,first,last]
            cols=ints(770)
            lines=[line()for i in range(770)]
            dim=ints(79);keys=np.fromfile(f,np.uint64,855);assert ints()[0]==2
            lines.extend(line()for i in range(7))
            for i,(w,r)in enumerate(lines):put(M[:,i],w,r)
        rows=[];meta=[]
        with (here/('extra%d.bin'%first)).open('rb')as f:
            while (i:=ints()).size:
                key=int(np.fromfile(f,np.uint64,1)[0])
                w,r=line()
                rows.append((w,r));meta.append((w,int(i[0]),key))
        if not first:
            extra=meta
            A=np.zeros((t,len(meta),855),dtype=np.int32)
        else:assert extra==meta
        for i,(w,r)in enumerate(rows):put(A[:,i],w,r)
    return M%13,A%13,cols,keys,extra

def mat(a):return nmod_mat(a.tolist(),13)
def ar(x):return np.array(x.tolist(),np.int32)
if __name__=='__main__':
    M,A,cols,keys,meta=readmat()
    print("extra rows",len(meta),flush=True)
    V=mat(M[0,:770,cols].T).inv()
    X=mat(M[0,770:][:,cols])*V
    assert X*mat(M[0,:770])==mat(M[0,770:])
    H=mat(A[0][:,cols])*V
    assert H*mat(M[0,:770])==mat(A[0])
    E=mat(A[1])-H*mat(M[1,:770])
    Y=E-mat(ar(E)[:,cols])*V*mat(M[0,:770])
    print("s rank gain",Y.rank())
    if Y.rank():
        y=ar(Y)
        i=int(np.flatnonzero(np.any(y!=0,axis=1))[0]);p=int(np.flatnonzero(y[i])[0])
        print("location",i,meta[i],p,keys[p])
        with (here/'gain.txt').open('w')as f:print(i,*meta[i],p,*ar(H)[i].tolist(),file=f)

