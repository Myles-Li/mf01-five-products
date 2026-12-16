"""Verify a polynomial projection certificate, independent of the row elimination."""
from matrix176 import *
from pathlib import Path
base=Path(__file__).resolve().parent
weights=(0,3,6,9,12,15,18,6,12)
blocks=(17,19,21,25,20,21,34)
def raw(max_d=45,level=1):
    ee,args,ct,cu,matrix,gate=prepare(level=level)
    for w,bk in zip(blocks,matrix()):
        for k,v in enumerate(bk):
            if w+weights[k]<=max_d:yield w+weights[k],v
hidden=[6,5,4,8,3,7,2]
depth=[48,50,52,52,49,51,51]
def verify(name='proj7.cert',piv=hidden,depths=depth,z_chart=False,raw_lim=53,report=True):
    eq=list(raw(raw_lim))
    dct=[[{}for _ in eq]for i in piv]
    with (base/name).open() as f:
        for line in f:
            row=list(map(int,line.split()))
            i,n,j,A,B,D,h,v=row
            assert 0<=i<len(piv) and 0<=j<len(eq) and min(A,B,D,h)>=0 and 1<=v<13
            assert n==depths[i]
            Z=depths[i]-eq[j][0]-A-2*B-4*D-5*h
            assert Z>=0
            key=Z,A,B,0,D,0,0
            assert key not in dct[i][j]
            dct[i][j][key]=v
    outs=[]
    for i,k in enumerate(piv):
        target=[nil]*9
        for p,(_,v) in zip(dct[i],eq):
            if not p:continue
            m=T.from_dict(p)
            for l in range(9):target[l]+=m*v[l]
        for j in piv:
            rhs=(z**(depths[i]-weights[k]) if z_chart else one) if k==j else nil
            assert target[j]==rhs,(i,j,len(target[j]-rhs))
        if report:print('Verified component',k,'D',depths[i],'target',target[k],'sizes',[len(t)for t in target],flush=True)
        outs.append(target)
    return outs
if __name__=='__main__':
    verify()
