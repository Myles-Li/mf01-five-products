"""Characteristic 13, full variables. Rebuild the 17 necessary rows and gamma."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx,ctx
from pathlib import Path
from itertools import combinations
from math import comb
ctx.threads=1
folder=Path(__file__).resolve().parents[1]/'tmp'/'nonpar'
R=nmod_mpoly_ctx.get(tuple('abcdfhvu'),13)
a,b,c,d,f,h,v,u=vars0=R.gens()
weights=(1,2,3,4,5,6,7,13)
I=a**0; O=0*a

def check(file,rows,weights0):
    with (folder/file).open('r')as reader:
        assert tuple(map(int,next(reader).split()))==(13,len(weights0))
        i=0
        for i,row in enumerate(rows,1):
            w,n=map(int,next(reader).split())
            assert w==weights0[i-1] and n==len(row),(i,w,n,len(row))
            prev=None; total=O; chunk={}
            for _ in range(n):
                c0,d0,f0,h0,v0,u0,b0,k=map(int,next(reader).split())
                low=b0,c0,d0,f0,h0,v0,u0
                aa=w-sum(j*n0 for j,n0 in zip(weights[1:],low))
                e=aa,*low
                assert min(e)>=0 and 0<k<13 and (prev is None or prev>e)
                prev=e
                chunk[e]=k
                if len(chunk)>=8192:
                    total+=R.from_dict(chunk)
                    chunk.clear()
            total+=R.from_dict(chunk)
            assert total==row,(i,w,n)
            assert int(row(0,0,0,0,0,0,0,1))==0
            print(file,i,w,n,'agree',flush=True)
            del total,row
        assert i==len(weights0) and not reader.read().strip()

def cv(A,B,j):
    return sum((A[i]*B[j-i]for i in range(max(0,j+1-len(B)),min(j+1,len(A)))),O)
def mul(A,B,n):
    return [cv(A,B,j)for j in range(n+1)]
def det(A):
    # Append each row by exterior multiplication. Keys give the selected columns.
    parts={():I}
    for i,row in enumerate(A):
        parts={k:sum(((-1)**(i-j)*row[s]*parts[k[:j]+k[j+1:]]for j,s in enumerate(k)),O)
               for k in combinations(range(len(A)),i+1)}
    return parts[tuple(range(len(A)))]
seed=[I,a,b,c,d,f,h]
W=mul(seed,seed,6)+[v]
P=W+[O]*5+[-u*z for z in W]+[O]*12
P2=mul(P,P,16)
P4=mul(P2,P2,16)
P7=mul(mul(P4,P2,16),P,16)
H=P7[:13]+[P7[j]-a**13*P7[j-13]for j in range(13,17)]
B=mul(mul(P4,P4,8),P2,8)
assert H[:7]==seed and mul(H,H,16)==P[:17] and mul(B,B,8)==H[:9]
G=[cv(H,H,j)-P[j]for j in range(33)]
gamma=-G[19]
P[19]-=gamma
G[19]=cv(H,H,19)-P[19]
assert not G[19] and P[19]==-u*W[6]-gamma
check("base.dat",[gamma],[19])

# Work with ordinary increasing x-powers in the Euclidean division.
beta=B[1]/2
assert beta==a/4
S=H[::-1]
B0=B[::-1]
J=[cv(B0,B0,i)-S[i]for i in range(8)]
E=G[:19:-1]  # G_0,..,G_12 in increasing x-powers
assert len(E)==13
L=[O]*5
for i in range(4,0,-1):
    L[i]=E[i+8]
    for k,x in enumerate(B0): E[i+k]=E[i+k]-L[i]*x
assert not any(E[9:])

def project(U):
    row=[x-U[8]*b0 for x,b0 in zip(U,B0)]
    return row[6],row[5],row[3]-beta*row[4]
j=project(J+[O])
e=project(E)
Q=project(mul(L,L,8))
high=[J[7],G[17],G[18],L[3]-beta*L[4],E[7]-B0[7]*E[8]]
def last_gate():
    # L_3=beta L_4 is used only in the first two entries of Q.
    Lv=L.copy()
    Lv[3]=beta*L[4]
    A,B1,_=project(mul(Lv,Lv,8))
    q1=2*L[2]+(beta**2-B0[6])*L[4]
    q2=2*L[1]+2*beta*L[2]-B0[5]*L[4]
    assert A==L[4]*q1 and B1==L[4]*q2
    assert Q[0]-A==high[3]*(L[3]+Lv[3]) and Q[1]-B1==2*high[3]*L[2]
    yield det([j,e,[A,B1,Q[2]]])
    # Algebraically clear L_4 from resultant before evaluating.
    X=j[0]*e[1]-j[1]*e[0]
    Y=e[0]*q2-e[1]*q1
    D=j[0]*q2-j[1]*q1
    yield L[4]*D*D-4*X*Y

def differential(const,p,s,r):
    # R7=0; solve (6W-theta W)(const-R)-W theta R=HC directly.
    Y=[O,p,3*beta*p,s,r,O,O,O]
    C=[]
    def residual(i):
        return ((6-i)*W[i]*const if i<8 else O)-cv(H,C,i)-sum(
            ((6+i-2*k)*W[k]*Y[i-k]for k in range(max(0,i-len(Y)+1),min(8,i+1))),O)
    for i in range(5):
        C.append(residual(i))
        assert not residual(i)
    Y[5]=residual(5)/11
    assert not residual(5)
    # Determine Y_6 using Cauchy inverse of B through degree 5.
    inv=[I]
    for i in range(1,6):inv.append(-cv(inv,B,i))
    assert mul(inv,B,5)==[I,O,O,O,O,O]
    Y[6]=-cv(inv,Y,6)
    assert not cv(inv,Y,6)
    first=[residual(6),residual(7)]
    for i in range(8,15):
        Y.append(residual(i)/(6+i))
        assert not residual(i)
    full=first+[residual(i)for i in range(15,21)]
    # Verify the whole possible shift y^7 W is in the kernel.
    Y=[xi+(W[i-7]if i>=7 else O) for i,xi in enumerate(Y)]
    assert [residual(i) for i in range(21)]==[O]*6+first+[O]*7+full[2:]
    return full

pairs=((2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5))
assert pairs==tuple((i,j)for i,j in combinations(range(2,8),2)if i+j<=9)
def minors():
    M=[differential(*(I if j==k else O for j in range(4)))for k in range(4)]
    for i,j0 in pairs:
        yield det([[row[0],row[1],row[i],row[j0]]for row in M])

def horner(poly,k,value):
    # Synthetic division at value, including repeated roots in characteristic 13.
    x=vars0[k]
    cols=[{}for _ in range(poly.degrees()[k]+1)]
    for m,t in poly.to_dict().items():
        cols[m[k]][m[:k]+(0,)+m[k+1:]]=t
    q=r=O
    for coef in reversed(cols):
        q,r=q*x+r,r*value+R.from_dict(coef)
    assert poly==(x-value)*q+r
    return q,r

def secant():
    l=a/3
    P2=2*b-6*l*l
    P4=2*d+P2**2/4
    P6=-(P2**3+2*P2*P4)/7
    c0=l**3+l*P2/2
    f0=-l*d
    h0=l*l*d+(P6-P2*d)/2
    root=[I,a,b,c0,d,f0,h0]
    shifted=[sum(comb(n,6-j)*l**(n+j-6)*c for n,c in
                 ((6,I),(4,P2),(2,P4),(0,P6))if n+j>=6) for j in range(7)]
    assert mul(root,root,6)==shifted
    F=high.copy(); A=[]; delta=[]
    for k,value in ((2,c0),(4,f0),(5,h0),(6,O),(7,-2*l**13)):
        col,F=zip(*(horner(z,k,value)for z in F))
        A.append(col)
        delta.append(vars0[k]-value)
    assert not any(F)
    for i in range(5): assert sum(r[i]*h for r,h in zip(A,delta))==high[i]
    return det(A)
def rows():
    yield from high
    yield from last_gate()
    yield from minors()
    yield secant()
check("symbol.dat",rows(),[9,17,18,21,25,82,86,36,37,38,39,40,38,39,40,40,56])
print("All 17 homogeneous inputs and gamma agree.")
