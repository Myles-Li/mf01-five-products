"""Independent synthetic check of repair for seven different corrections.
Nontrivial odd dimensions, noncontiguous pivots, shift 2, d=83, budget 144.
No original problem data required.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,os,ctypes
from flint import nmod_poly,nmod_mat,ctx
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
home=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()if len(sys.argv)>1 else home.parent/"agent_cross"/"accelerate168"/"rsolve.exe"
s=nmod_poly([0,1],13);I=s**0;O=s*0
n,m=19,50
cw=[0]*6+[min(20,(j-3)//2)for j in range(6,m)]
cw[5]=0
rw=[166]*n+[104,107,108,109,110,111,117]
cols=[0,49,3,5,8,10,13,16,18,21,24,27,30,32,35,37,40,43,47]
A=[[int(i==j)for j in range(n)]for i in range(n)]
for r in range(8):
    for i in range(n):
        j=(i+2*r+1)%n
        assert i!=j
        A[i]=[(x+(r+i+1)*y)%13 for x,y in zip(A[i],A[j])]
V=nmod_mat(A,13).inv().tolist()
P=[[int(j==cols[i]) if j in cols else (0 if i in(0,2)and cw[j] else (i*i+7*j+2*i*j+1)%13)
       for j in range(m)]for i in range(n)]
d=[(1+s)**83,(1+2*s)**61]+[I]*(n-2)
M=[[sum((A[i][k]*d[k]*P[k][j]for k in range(n)),O) for j in range(m)]for i in range(n)]
R=[]
for i in range(7):
    r=[I*int(i!=2),I*int(i!=1),s**(rw[n+i]//2)]
    r.extend(((i+j+3)%13)*s**(1+((3*i+2*j)%39))for j in range(3,n))
    R.append(r)
T=[[sum((r[k]*P[k][j]for k in range(n)),O)for j in range(m)]for r in R]
fac=[3+4*s,1+s**201,
     I,1+s,I+(1+s)**3,I+(1+2*s)**4,I,I+(1+s)**2*(1+2*s)**7,
     O,O,I,I,I,I]
def combine(F,L):
    return [[F[0]*x for x in L[0]]]+[[F[i+1]*x-F[i+7]*y for x,y in zip(L[i],L[0])]for i in range(1,7)]
def factor(row):
    h=I
    for j in (0,1):h=h*(d[j]//d[j].gcd(row[j]))
    return h/int(h[0])
K=list(map(factor,combine(fac,R)))
assert [p.degree()for p in K]==[144,83,61,141,140,0,135]
def write(w):
    order=cols[1::2]+cols[::2]
    (w/"in.meta").write_text(" ".join(map(str,[n,m,7,2,166]+order+cw+rw)))
    blob=bytearray();err=-1
    for i,row in enumerate(M+T):
        U=[x(s-2)for x in row]
        assert all(2*x.degree()+cw[j]<=rw[i]for j,x in enumerate(U))
        for k in range(rw[i]//2+1):
            for j,x in enumerate(U):
                if 2*k+cw[j]<=rw[i]:
                    if i==n+6 and k==0 and j==48:err=len(blob)
                    blob.append(int(x[k]))
    (w/"in.bin").write_bytes(blob)
    assert err>0 and 48 not in order
    blob[err]=(blob[err]+1)%13
    (w/"bad.bin").write_bytes(blob)
    raw=b"".join(bytes(int(x[k])for k in range(202))for x in fac)
    (w/"in.fac").write_bytes(raw)
def call(w,st,status=0):
    v=subprocess.run([exe,*st.split()],cwd=w,capture_output=True,text=True)
    if v.returncode!=status:raise AssertionError((st,v.returncode,v.stdout,v.stderr))
    print(st,(v.stderr or v.stdout).strip().splitlines()[-1])
    if st.startswith("repair")and status==0:
        from audit_repair168 import check_export
        (w/"rep.log").write_text(v.stdout)
        check_export(w/"in.fac",w/"out.fac",w/"rep.log")
def independent(w):
    f=(w/"out.fac").read_bytes();width=len(f)//14;assert len(f)==width*14
    F=[nmod_poly(list(f[i*width:(i+1)*width]),13)for i in range(14)]
    expected=fac[:]
    expected[0]*=K[0]
    expected[0]=expected[0]/int(expected[0].leading_coefficient())
    for i in range(1,7):
        for j in (i+1,i+7):expected[j]*=K[i]
    assert expected==F
    for r,t in zip(combine(F,R),combine(F,T)):
        assert all(not x%y for x,y in zip(r,d))
        H=[x//y for x,y in zip(r,d)]
        Z=[sum((h*int(V[k][j])for k,h in enumerate(H)),O)for j in range(n)]
        assert all(sum((v*M[k][j]for k,v in enumerate(Z)),O)==t[j]for j in range(m))
    print("Exact export and direct polynomial product verified for all",7*m,"entries.")
with TemporaryDirectory(dir=home)as td:
    w=Path(td);write(w)
    call(w,"repair in.meta in.bin in.fac too_short.fac 143",5)
    call(w,"repair in.meta in.bin in.fac out.fac 144")
    independent(w)
    call(w,"verify in.meta in.bin out.fac -1")
    call(w,"verify in.meta bad.bin out.fac -1",4)

