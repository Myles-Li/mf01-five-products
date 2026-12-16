"""Merged finite chart, non-square even families C."""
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


from itertools import permutations
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*f*det([r[:i]+r[i+1:]for r in A[1:]])for i,f in enumerate(A[0]))
def sol(A,b):
    return [det([r[:i]+[f]+r[i+1:]for r,f in zip(A,b)])for i in range(len(A))]
def modnone(f):return f
def gate(P,mod=modnone):
    # P is a dict, integer ordinary degrees.
    O=P[32]*0
    def red(x):return mod(O+x)
    def shift(f,n):return {i+n:t for i,t in f.items()}
    def add(f,g,w=1):return {j:red(f.get(j,O)+w*g.get(j,O))for j in set(f)|set(g)}
    def section(f,lo,hi):return {j:t for j,t in f.items()if lo<=j<=hi}
    def mul(f,g,low=0):
        h={}
        for i,x in f.items():
            if x:
                for j,y in g.items():
                    if i+j>=low and y:h[i+j]=h.get(i+j,O)+x*y
        return {i:red(x)for i,x in h.items()}
    def square(f):return mul(f,f)
    assert P.get(31,O)==0
    # First 16 descending terms P^7, first 8 descending terms P^10.
    def upper(n,d):
        h={0:O+1}
        for j in range(1,n+1):
            h=mul(h,P,32*j-d)
        return shift(h,d-32*n)
    S=upper(7,16)
    B=upper(10,8)
    G=add(square(S),P,-1)
    J=add(square(B),S,-1)
    assert not any(t for j,t in G.items() if j>=16)
    assert not any(t for j,t in J.items() if j>=8)
    L={}
    R=section(G,0,12)
    for j in range(4,-1,-1):
        t=R.get(j+8,O)
        R=add(R,shift(B,j),-t)
        if j:L[j]=t
    Q=square(L)
    Q=add(Q,B,-Q.get(8,O))
    F=[J.get(7,O),G.get(15,O),G.get(14,O),G.get(13,O),L[3],R.get(7,O)]
    V=[[x.get(i,O) for x in [J,R,Q]] for i in [6,5,3]]
    return F,V,[L[i]for i in [4,3,2,1]]


R=T.get(('v','w','s'),13)
v,w,s=R.gens()
I=v**0;O=0*v
def base(terms):
    P={}
    for a,k,d in terms:
        for i in range(k+1):
            P[2*i+d]=P.get(2*i+d,O)+a*comb(k,i)*(-1)**(k-i)
    return P
def family(V,U=O):
    return [(I,16,0),(U,15,0),(V,14,0)]
def mat(V,U=O):
    rows=[]
    for col in [[(s,i,1)]for i in [14,13]]+[[(s,0,13)],[(s,11,1)],[(s,3,13),(s*U,2,13),(s*V,1,13)]]+[[(s,i,1)]for i in [9,10,12,8,7]]:
        P=base(family(V,U)+col)
        F,T,L=gate(P,lambda x:x%(s*s))
        rows.append([x.derivative(2) for x in F[:2]+F[3:]+T[1]+T[2]])
    return [list(q) for q in zip(*rows)]
H=mat(v)

def matK(r):
    return H[:5]+[[4*r*r*x-4*r*y+z for x,y,z in zip(H[i],H[i+1],H[i+2])] for i in [5,8]]
def select(M,cols):return [[row[i]for i in cols]for row in M]

def even(i):
    P=base(family(v)+[(s,i,0)])
    F,T,L=gate(P,lambda x:x%(s*s))
    return [x.derivative(2) for x in [F[2]]+T[0]]
def exact(n,d):
    q=n//d
    assert q*d==n
    return q
def Keff(i,scale=I):
    a,b=even(i),even(13)
    return [x*scale-exact(y*a[0]*scale,b[0]) for x,y in zip(a[1:],b[1:])]
print('f13',even(13))
def K(A,w):return 4*w*w*A[0]-4*w*A[1]+A[2]
K11=K(Keff(11),w)
vK9=K(Keff(9,v),w)
assert vK9==11*v**4*(v**4+3*w)+8*w*w
print('K11',K11.factor(),'v K9',vK9.factor())
print('D10 response', (matK(w)[5][6]-exact(matK(w)[5][0]*48,35*v**2)).factor())
assert K11==(5*v**4-64*w)*(7*v**4+64*w)/20480
def finiteTest():
    # Unknowns I, B', D, Delta*B10/20480
    M=select(matK(w),list(range(5)))
    for i,row in enumerate(M):row.append([O,O,O,O,O,I,-2*I][i])
    M.append([O,O,O,-K11,-4*w,-I/2])
    m1=det(M[:4]+M[5:7])
    m2=det(M[:4]+[M[5],M[-1]])
    a=det(select(matK(w),list(range(5)))[:5])
    print("critical a",a.factor())
    print('exceptions tests',a.gcd(m1.resultant(m2,1)).factor())
    assert a.gcd(m1.resultant(m2,1))==v**7
    for p in (v+8,v*v+3*v+10):
        print('m1,m2',m1%p,m2%p)
    # w=infty separately
    def leading(f):return R.from_dict({(i,0,0):c for (i,j,k),c in f.to_dict().items() if j==2})
    print('infty',a.gcd(leading(m1)).gcd(leading(m2)).factor())
    assert a.gcd(leading(m1)).gcd(leading(m2))==v**5
    # Critical Delta=0 in residue
    M=select(matK(w),list(range(6)))
    for i,row in enumerate(M):row.append([O,O,O,O,O,I,-2*I][i])
    M.append([O,O,O,O,-4*v*w,-vK9,-v/2])
    for r in (7*v**4,8*v**4):
        A=[[x.compose(v,r,O)for x in row]for row in M]
        m0=det(A[:7])
        m1=det(A[:6]+A[7:])
        print('later',r,m0.factor(),m1.factor(),m0.gcd(m1).factor())
        assert m0.gcd(m1)==v**13
    # Without the added Delta and even rows
    B=select(matK(w),list(range(5)))
    m1=det(B[:4]+B[5:6])
    m2=det(B[:4]+B[6:])
    assert a.gcd(m1.resultant(m2,1))==v**7
    assert a.gcd(leading(m1)).gcd(leading(m2))==v**5
    print('Five ordinary columns full rank')
finiteTest()

def curve2():
    from itertools import combinations
    # Here v = U, V = -U^2/2
    A=mat(-v**2/2,v)
    F,T,L=gate(base(family(-v**2/2,v)))
    assert not any(F)
    print('Second curve T1',T[0])
    assert T[0]==[0,9*v**13,0]
    for i in [5,7]:
        M=select(A[:5]+[A[i],A[i+3]],[0,1,2,3,4,7])
        gcd=O
        for s0 in combinations(M,6):gcd=gcd.gcd(det(s0))
        print('Second curve six-row gcd',i,gcd.factor())
        assert gcd==v**(13 if i==5 else 31)
curve2()
