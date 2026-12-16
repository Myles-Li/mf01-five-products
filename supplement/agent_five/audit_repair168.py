"""Metadata and export checks for the full scalar certificate.
Reads only metadata, plan, coefficient files, logarithm and file sizes.
No extraction or verification of the full 221 MB matrix.
"""
from pathlib import Path
import os,ctypes,sys,hashlib
from bisect import bisect_right
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError("keep assertions")
here=Path(__file__).resolve().parent
home=here.parent
folder=home/"tmp"/"nonpar"
path=home/"scalar168"/"plan2.txt"
def read_coeff(name):
    raw=name.read_bytes()
    assert len(raw)%14==0 and max(raw)<=12
    k=len(raw)//14
    return [row.rstrip(b'\0')for row in [raw[i*k:(i+1)*k]for i in range(14)]]
def check_export(infile,outfile,log):
    F=read_coeff(infile);G=read_coeff(outfile)
    k={}
    for line in log.read_text().splitlines():
        if line.startswith('factor['):
            i=int(line[7:8]);assert line[8:22]=='] (ascending s'
            h=list(map(int,line.split(')')[1].split()))
            assert h[0]==1 and len(h)<=145 and max(h)<=12 and min(h)>=0
            k[i]=h
    assert len(k)==7 and F[1]==G[1]
    # Rebuild independently using exact big-integer multiplication in radix
    # 65536: 145*12^2 < 2^16, so no carries between polynomial coefficients.
    def pack(r):
        x=bytearray(2*len(r))
        x[::2]=r
        return int.from_bytes(x,"little")
    for i,indices in enumerate([(0,),(2,8),(3,9),(4,10),(5,11),(6,12),(7,13)]):
        for j in indices:
            h=k[i];p=pack(F[j])*pack(bytes(h))
            a=p.to_bytes(2*(len(F[j])+len(h)),"little")
            out=bytes((x+256*y)%13 for x,y in zip(a[::2],a[1::2])).rstrip(b'\0')
            if not j:
                c=pow(out[-1],-1,13)
                out=bytes(x*c%13 for x in out)
            assert out==G[j]
    print("corrected file checked, correction slots", [len(k[i])-1 for i in range(7)])
def basic():
    with path.open()as f:
        D,m,n,t=map(int,next(f).split());assert (n,m,D)==(1995,3026,166)
        rows=[list(map(int,next(f).split()))for _ in range(n)]
        for _ in range(t):next(f)
        M=list(map(int,next(f).split()))
    w=[3,4,5,6,7,13]
    assert len(M)==len(set(M))==m and max(M)<2**42
    cw=[sum(x*((k>>(35-7*i))%128)for i,x in enumerate(w))for k in M]
    rw=[r[0]for r in rows]+[104]+[104+x for x in w]
    sel=[r[3]for r in rows]
    assert len(sel)==len(set(sel))==n and min(sel)>=0 and max(sel)<m
    assert sorted(cw)==cw and sorted(rw[:n])==rw[:n]
    meta=list(map(int,(folder/'scalar.meta').read_text().split()))
    assert meta==[n,m,7,2,D]+sel+cw+rw
    size=sum(bisect_right(cw,w-2*j)for w in rw for j in range(1+w//2))
    assert size==(folder/'scalar.bin').stat().st_size==221163452
    F=read_coeff(folder/"initial.coeff")
    mx=max(len(f)-1 for i,f in enumerate(F)if i!=1)
    assert mx==36247 and F[0][0] and all(F[2:8])
    print("order, bytes, degrees verified",size,rw[-7:],mx,D//2)
    print("input degrees",[len(f)-1 for f in F])
if __name__=="__main__":
    basic()
    if len(sys.argv)>1:check_export(folder/"initial.coeff",Path(sys.argv[1]),folder/"repair.log")

