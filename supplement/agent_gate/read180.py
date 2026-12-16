"""Read the 1946-row shifted matrix independently, no C++ invocation."""
from pathlib import Path
import os,ctypes,struct
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
from flint import nmod_mat,ctx
ctx.threads=1
import numpy as np
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("enable assertions")
def weight(k):
    return (0,3,6,9,12,15,18,6,12)[k%16]+(k//16)%128+4*((k//2048)%32)+5*(k//65536)
def evaluate(value=1):
    with (here/'poly.bin').open('rb')as fh:
        def read():return struct.unpack('<i',fh.read(4))[0]
        def vec():return np.frombuffer(fh.read(read()*4),dtype='<i4')
        basis=vec()
        cols=vec()
        n=len(cols)
        assert n==len(set(cols))==1946 and min(cols)>=0 and max(cols)<2373
        Y=np.array([weight(int(x))for x in basis],dtype=int)
        assert len(Y)==len(set(basis))==2373 and np.all(Y[1:]>=Y[:-1])and Y[-1]==75
        X=nmod_mat(n,n,13)
        cnt=0;wr=0
        white=(here/'path_1.txt').read_text().splitlines()
        assert len(white)==n
        for i,c in enumerate(cols):
            D=read()
            assert read()==-1
            m,j,k,w=map(int,white[i].split())
            assert m==D and w==c and j in [-1,0,1]
            v=np.frombuffer(fh.read(read()),dtype=np.uint8)
            cnt+=int(np.count_nonzero(v))
            wr+=m
            row=np.zeros(len(Y),dtype=np.int32)
            for h in range(D//2+1):
                count=int(np.searchsorted(Y,D-2*h,side='right'))
                size=(count+15)&~15
                assert np.all(v[:count]<13)and not np.any(v[count:size])
                row[:count]+=pow(value,h,13)*v[:count].astype(np.int32)
                v=v[size:]
            assert not len(v)
            for j,x in enumerate((row[cols]%13).tolist()):
                X[i,j]=x
        assert not fh.read()
        wc=int(sum(Y[cols]))
        assert (wr,wc,cnt)==(115219,61926,66125634)
        print('weights',wr,wc,'degree bound',(wr-wc)//2,'terms',cnt,flush=True)
        return X
if __name__=='__main__':
    X=evaluate()
    d=int(X.det())
    assert d==7
    print('determinant at T=1:',d)
