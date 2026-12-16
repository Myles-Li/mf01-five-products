"""Parallel finite branch, the seven special fibres from just the original 770 rows."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_poly as Poly,ctx
ctx.threads=1


from pathlib import Path
folder=Path(__file__).resolve().parents[1]/'agent_five'/'parunit'

from flint import nmod_mat
import struct
from sys import argv
if len(argv)>1:folder=Path(argv[1])
weights=(3,4,5,6,7,13)
def wt(k):return sum(((k>>(7*(5-i)))&127)*w for i,w in enumerate(weights))
def read(f,n):
    return struct.unpack('<'+'I'*n,f.read(4*n))
def read_row(f):
    d,size=read(f,2)
    data=f.read(size)
    assert len(data)==size and (not data or max(data)<13)
    return d,data
def unpack(d,data,dim,first,last):
    vals=[]
    j=0
    for k in range(d//2+1):
        width=max(0,min(last,dim[d-2*k])-first)
        n=16*((width+15)//16)
        assert not any(data[j+width:j+n])
        # Each base-65536 digit is at most 40*12^2, so no carry.
        raw=bytearray(2*width)
        raw[::2]=data[j:j+width]
        vals.append(int.from_bytes(raw,'little'))
        j+=n
    assert j==len(data)
    return vals
def read_piece(first,last):
    path=[list(map(int,line.split()))for line in (folder/'path.txt').read_text().splitlines()]
    assert path[0]==[78,2,855,770] and len(path)==771
    with (folder/f'mat{first}.bin').open('rb') as f:
        assert read(f,6)==(78,2,855,770,first,last)
        assert list(read(f,770))==[r[3]for r in path[1:]]
        rows=[read_row(f)for _ in range(770)]
        assert [d for d,p in rows]==[r[0]for r in path[1:]]
        dim=read(f,79)
        mons=struct.unpack('<855Q',f.read(855*8))
        assert len(set(mons))==855
        ws=list(map(wt,mons))
        assert ws==sorted(ws)
        assert all(sum(w<=j for w in ws)==dim[j]for j in range(79))
        assert read(f,1)==(2,)
        goals=[read_row(f)for _ in range(7)]
        assert [d for d,p in goals]==[38,41,42,43,44,45,51]
        assert not f.read()
    return mons,[unpack(d,data,dim,first,last)for d,data in rows+goals]

def specialize(coeff,b,w):
    x=sum(t*pow(b,k,13)for k,t in enumerate(coeff))
    return [v%13 for v in struct.unpack('<'+'H'*w,x.to_bytes(2*w,'little'))]
def verify():
    key1,A=read_piece(0,300)
    key2,B=read_piece(300,855)
    assert key1==key2
    rank={0:730,2:770,5:753,6:765,9:725,10:744,11:572}
    candidates={5:[7,3,6,8,8,11],11:[6,5,7,11,0,8]}
    for b in rank:
        rows=[specialize(l,b,300)+specialize(r,b,555)for l,r in zip(A,B)]
        t0=rows[770]
        vals=candidates.get(b)
        if vals:
            # The first deleted column of the transposed matrix is t0, not an input.
            tests=[[(z-k*y)%13 for z,y in zip(row,t0)]for k,row in zip(vals,rows[771:])]
        else:tests=[t0]
        mat=nmod_mat(rows[:770]+tests,13).transpose()
        E,r=mat.rref()
        assert r==rank[b]
        last=next(i for i in range(E.ncols()) if E[r-1,i])
        assert last<770
        print('b',b,'rank',r,'last pivot',last,'relations',vals if vals else 'gamma^2=0',flush=True)
    # b=11 has v=0.  b=5 has u=11 so the actual distance is 11 in F_13.
    H=[1,1,5,7,3,6,8]
    W=[sum(H[i-j]*H[j] for j in range(1+i))%13 for i in range(7)]+[8]
    x=Poly([0,1],13)
    P=(1-11*x**13)*Poly(W,13)
    # Mod x^17, 1/sqrt(P^13) = 1 - x^13 because P_1=2.
    S=P.pow_mod(7,x**17)*(1-x**13)%(x**17)
    assert not (S*S-P)%(x**17)
    gamma=int((P-S*S)[19])
    gamma_end=sum(w*pow(11,19-i,13)for i,w in enumerate(W))%13
    assert gamma==7 and not gamma_end
    print('b=5 actual gamma',gamma,'required',gamma_end)
    print('Seven special fibres excluded without the shift, extra row, or lowering.')
if __name__=='__main__':verify()
