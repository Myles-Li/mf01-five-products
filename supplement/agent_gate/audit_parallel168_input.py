"""Parallel finite chart; coefficient-by-coefficient input audit."""
import os,ctypes
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx as T,nmod_poly as Poly,ctx
from math import comb
ctx.threads=1


from pathlib import Path
folder=Path(__file__).resolve().parents[1]/'agent_five'/'parunit'

from itertools import combinations
R=T.get(('b','c','d','f','h','v','u'),13)
b,c,d,f,h,v,u=R.gens()
I=b**0;O=b*0
def cv(A,B,j):
    return sum((A[i]*B[j-i]for i in range(max(0,j-len(B)+1),min(j+1,len(A)))),O)
def mul(A,B,m):
    return [cv(A,B,j) for j in range(m+1)]
inputs=[I,I,b,c,d,f,h]
W=mul(inputs,inputs,6)+[v]
P=W+[O]*5+[-x*u for x in W]+[O]*12
P2=mul(P,P,16)
P4=mul(P2,P2,16)
P7=mul(mul(P4,P2,16),P,16)
H=P7[:13]+[P7[i]-P7[i-13] for i in range(13,17)]
B=mul(mul(P4,P4,8),P2,8)
assert mul(H,H,16)==P[:17] and mul(B,B,8)==H[:9]
assert H[:7]==inputs
G=[cv(H,H,j)-P[j]for j in range(33)]
gamma=-G[19]
beta=B[1]/2
J=[cv(B,B,j)-H[j]for j in (9,10,11)]
L4=G[20];L3=beta*L4
L2=G[22]-B[1]*L3-B[2]*L4
L1=G[23]-B[1]*L2-B[2]*L3-B[3]*L4
L=[L4,L3,L2,L1]
E=[G[24+k]-cv(B,L,4+k) for k in range(4)]
E7,E6,E5=[E[i]-E[0]*B[i]for i in (1,2,3)]
q1,q2=[(cv(L,L,i)-L4**2*B[i])//(2*L4)for i in (2,3)]
assert all(2*q*L4==cv(L,L,i)-L4**2*B[i]for i,q in zip((2,3),(q1,q2)))
def br(a,b,c,d):return a*d-b*c
F=[J[0],G[17],G[18],G[21]-3*beta*L4,E7,
   br(J[1],J[2],q1,q2),br(J[1],J[2],E6,E5)]

def col(p,s,r):
    y=[O,p,3*beta*p,s,r,O,O,O]
    C=[]
    # Equation in ordinary descending coefficients, using R7=0.
    def c_eq(i):
        return ((6-i)*W[i] if i<8 else O)-sum(((6+i-2*j)*W[j]*y[i-j]for j in range(max(0,i-len(y)+1),min(i+1,8))),O)-cv(H,C,i)
    for j in range(5):
        C.append(c_eq(j))
        assert not c_eq(j)
    y[5]=c_eq(5)/(6+5)
    assert not c_eq(5)
    A=[]
    for i in range(1,6):
        A.append(y[i]-cv(A,B,i-1))
    y[6]=cv(A,B,5)
    out=[c_eq(6),c_eq(7)]
    for i in range(8,15):
        y.append(c_eq(i)/(6+i))
        assert not c_eq(i)
    out+=[c_eq(i)for i in range(15,21)]
    out+=[br(J[1],J[2],A[2]-(B[2]-beta**2)*A[0]/2,A[3]+beta*A[2]-B[3]*A[0]/2)]
    return out
zer=col(O,O,O)
mat=[zer]
for vals in ((I,O,O),(O,I,O),(O,O,I)):
    mat.append([x-y for x,y in zip(col(*vals),zer)])
def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in M[1:]])for i,v in enumerate(M[0])),O)
idx=[(0,1,i,8)for i in range(2,8)]+[(0,1,i,j)for i,j in combinations(range(2,8),2)if i+j<=9]
F+=[det([[row[i]for i in ids]for row in mat])for ids in idx]
F.append(br(E6,E5,q1,q2))
print(len(F),'inputs',sum(len(p) for p in F),'terms')
def check(path,A):
    with (folder/path).open('r')as reader:
        assert int(next(reader))==len(A)
        for j,p in enumerate(A):
            w,n=map(int,next(reader).split())
            data={}
            for _ in range(n):
                v0=list(map(int,next(reader).split()))
                m=tuple(v0[6:7]+v0[:6])
                assert len(v0)==8 and m not in data and 0<v0[-1]<13
                assert sum(i*l for i,l in zip(m,(2,3,4,5,6,7,13)))<=w
                data[m]=v0[-1]
            got=R.from_dict(data)
            print(j,w,n, 'agree'if p==got else 'opposite'if p==-got else 'different')
            assert p==got
        assert not reader.read().strip()
check('input.dat',F)
check('gamma.dat',[gamma,gamma*v,gamma*gamma,gamma*v*v,gamma*u])

def verify_examples():
    for b0,vals in ((5,(7,3,6,8,8,11)),(11,(6,5,7,11,0,8))):
        pt=(b0,*vals)
        assert all(not f(*pt)for f in F)
        assert int(gamma(*pt))==(7 if b0==5 else 0)
        print("seed",b0, "gamma",gamma(*pt),"inputs",list(map(int,[f(*pt)for f in F])))
verify_examples()
