"""Structural checks independent of present and polymat. Run without -O."""
from pathlib import Path
import os,ctypes,struct,sys
if not __debug__:raise RuntimeError("enable assertions")
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
for v in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:os.environ[v]='1'
import numpy as np
from bisect import bisect_right
from collections import Counter
here=Path(__file__).resolve().parent
W=(0,3,6,9,12,15,18,6,12)
CASES={180:(here,49,1,2373,1946),
       176:(here.parent/'agent_cross/q4',51,1,2342,2098),
       170:(here.parent/'agent_cross/q4_170',49,6,2342,2046)}
def wt(m):
    i,z,d,h=m
    assert 0<=i<9 and 0<=z<128 and 0<=d<32 and 0<=h<32
    return W[i]+z+4*d+5*h
def decode(x):
    h,x=divmod(x,65536)
    d,x=divmod(x,2048)
    z,i=divmod(x,16)
    m=(i,z,d,h)
    wt(m)
    return m
def times(m,j,n=1):
    a=list(m)
    a[j+1]+=n
    return tuple(a)
def source(file):
    full=file.name=='relative.txt'
    with file.open('rb') as f:
        if full:assert tuple(map(int,f.readline().split()))==(9,36)+W
        for expected in ([a+b for a in (17,19,21,25) for b in W] if full else (6,7,9,10,11,12)):
            w,n=map(int,f.readline().split())
            assert w==expected and n>0
            data={}
            for _ in range(n):
                i,z,d,h,k,a=map(int,f.readline().split())
                m=(i,z,d,h)
                assert k>=0 and wt(m)+2*k<=w and 1<=a<=12
                assert (m,k) not in data
                data[m,k]=a
            yield w,data
        assert not f.read().strip()
def read(f):return struct.unpack('<i',f.read(4))[0]
def integers(f):
    n=read(f)
    assert 0<n<10000
    return list(struct.unpack('<%di'%n,f.read(4*n)))
class Audit:
    def __init__(self,case):
        self.case=case
        self.path,self.top,shift,nb,nr=CASES[case]
        with (self.path/'poly.bin').open('rb') as f:
            self.basis=list(map(decode,integers(f)))
            self.cols=integers(f)
        self.plan=[tuple(map(int,r.split())) for r in (self.path/f'path_{shift}.txt').read_bytes().splitlines()]
        self.pos={m:i for i,m in enumerate(self.basis)}
        assert len(self.pos)==len(self.basis)==nb and len(self.cols)==len(set(self.cols))==len(self.plan)==nr
        assert min(self.cols)>=0 and max(self.cols)<nb
        assert all(45<=r[0]<=75 for r in self.plan)
        assert all(r[0]<=s[0] for r,s in zip(self.plan,self.plan[1:]))
        assert nr%2==0
        self.weights=list(map(wt,self.basis))
        assert self.weights==sorted(self.weights) and self.weights[-1]==75 and self.weights[0]==0
        self.dim=[bisect_right(self.weights,d) for d in range(76)]
        self.blocks=[[(self.dim[t],16*((self.dim[t]+15)//16)) for t in range(w,-1,-2)] for w in range(76)]
        self.length=[sum(k for n,k in b) for b in self.blocks]
        self.low=self.dim[self.top]
        expected=self.basis[:self.low]
        for w in range(self.top+1,76):
            expected.extend(times(m,1) for m in self.basis if wt(m)==w-4)
        assert expected==self.basis
        count=0
        for m in self.basis:
            if self.top<=wt(m)<=74:
                assert m[2]>0 and times(m,1,-1) in self.pos
                count+=1
            if self.top<wt(m)+4<=75:assert times(m,1) in self.pos
        self.nhigh=count
        self.stats=Counter()
    def vector(self,f,w):
        unit,n=read(f),read(f)
        assert 0<=w<=75 and ((0<=unit<self.dim[w] and not n) or (unit==-1 and n==self.length[w]))
        self.stats['vectors']+=1
        if unit>=0:
            assert self.weights[unit]==w
            self.stats['units']+=1
            return unit
        v=f.read(n)
        assert len(v)==n
        arr=np.frombuffer(v,dtype=np.uint8)
        assert arr.max()<13
        self.stats['nnz']+=int(np.count_nonzero(arr))
        self.stats['cells']+=n
        u=0
        for width,padded in self.blocks[w]:
            assert not any(v[u+width:u+padded])
            self.stats['padding']+=padded-width
            u+=padded
        assert u==n
        return v
    def relations(self):
        prev=45
        with (self.path/'relations.bin').open('rb') as f:
            assert read(f)==self.top
            while True:
                w=read(f)
                if w==-1:break
                assert prev<=w<=self.top
                prev=w
                v=self.vector(f,w)
                assert type(v)==bytes and np.any(np.frombuffer(v,dtype=np.uint8))
                yield -1,w,v
            assert list(map(decode,integers(f)))==self.basis[:self.low]
            for j,t in enumerate((1,4,5)):
                for m in self.basis[:self.dim[self.top-t]]:
                    w=read(f)
                    assert w==wt(m)+t
                    v=self.vector(f,w)
                    target=times(m,j)
                    if target in self.pos and wt(target)<=self.top:assert v==self.pos[target]
                    else:assert type(v)==bytes
                    yield j,w,v
            for i in range(9):
                w=read(f)
                assert w==W[i] and self.vector(f,w)==self.pos[i,0,0,0]
            assert not f.read()
    def poly(self,raw):
        with (self.path/'poly.bin').open('rb') as f:
            assert list(map(decode,integers(f)))==self.basis and integers(f)==self.cols
            for r,(w,j,i,c) in enumerate(self.plan):
                assert w==read(f) and j in (-1,0,1) and c==self.cols[r] and self.weights[c]<=w
                if j<0:assert 0<=i<len(raw) and raw[i]==w
                else:assert 0<=i<r and self.plan[i][0]+(1,4)[j]==w
                v=self.vector(f,w)
                assert type(v)==bytes
                yield w,j,i,v
            assert not f.read()
    def layout(self):
        for name in ('relative.txt','six.txt'):
            total=0
            for w,v in source(self.path/name):
                total+=len(v)
                if name=='six.txt':
                    for m,k in v:
                        assert self.pos[m]<self.dim[w-2*k]
                    assert (w+16)//2<=14
            print(name,total,'terms, no duplicates')
        records=[(w,v) for j,w,v in self.relations() if j<0]
        raw=[w for w,v in records]
        before=self.stats.copy()
        kinds=Counter()
        for w,j,i,v in self.poly(raw):
            kinds[j]+=1
            if j<0:assert v==records[i][1]
        nw=sum(w for w,j,i,c in self.plan)-sum(self.weights[c] for c in self.cols)
        print('case',self.case,'basis',self.low,len(self.basis),'high z-splits',self.nhigh,'raw',len(raw),'sources',dict(kinds),'weight delta',nw)
        print('relations',dict(before),'poly',dict(self.stats-before))
if __name__=='__main__':
    for k in list(map(int,sys.argv[1:])) or CASES:Audit(k).layout()
