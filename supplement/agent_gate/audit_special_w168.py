"""Independent input audit and terminal checks, fixed b=4 and b=10."""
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
import sys
from itertools import permutations
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
folder=Path(__file__).resolve().parents[1]/'agent_five'
R=nmod_mpoly_ctx.get(tuple('cdfhvu'),13)
c,d,f,h,v,u=vars0=R.gens()
wt=(3,4,5,6,7,13)
sh=(3,4,6,7,10,7,8,10,11,14,0)
I=c**0; O=0*c; a=I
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
    for k,value in ((0,c0),(2,f0),(3,h0),(4,O),(5,-2*l**13)):
        col,F=zip(*(horner(z,k,value)for z in F))
        A.append(col)
        delta.append(vars0[k]-value)
    assert not any(F)
    for i in range(5): assert sum(r[i]*h for r,h in zip(A,delta))==high[i]
    return det(A)

def ambient(k):
    global project,b,W,H,B,G,gamma,beta,B0,L,j,e,Q,high,q,ell
    b=k*I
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
        L[i]=beta*L[4] if i==3 else E[i+8]
        for k,x in enumerate(B0): E[i+k]=E[i+k]-L[i]*x
    assert not any(E[i] for i in (9,10,12))
    
    def project(U):
        row=[x-U[8]*b0 for x,b0 in zip(U,B0)]
        return row[6],row[5],row[3]-beta*row[4]
    j=project(J+[O])
    e=project(E)
    Q=project(mul(L,L,8))
    high=[J[7],G[17],G[18],E[11],E[7]-B0[7]*E[8]]
    
    ell=L[4]
    q=[x//ell for x in Q[:2]]
    assert q[0]*ell==Q[0] and q[1]*ell==Q[1]
def differential(const,p,s,r,t):
    # R7=t; solve (6W-theta W)(const-R)-W theta R=HC directly.
    Y=[O,p,3*beta*p,s,r,O,O,t]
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

    full.extend(const*G[19+i]-gamma*Y[i] for i in (1,3,4,5,6))
    full.extend([const*v*H[16]-gamma*C[4],-Y[14],const*G[26]-gamma*t])
    N=(gamma,ell,G[22],G[23],G[26]); n=const,p,s,r,t
    full.extend(N[k]*n[i]-N[i]*n[k]for i,k in combinations(range(1,5),2))
    assert len(full)==22
    Ln=[O]+[cv(Y,inv,i)for i in range(4,0,-1)]
    assert Ln[4]==p and Ln[3]==beta*p
    e0=project([Y[13-i]-cv(B0,Ln,i)for i in range(9)])
    q0=2*Ln[2]+(beta*beta-B[2])*p,2*Ln[1]+2*beta*Ln[2]-B[3]*p
    mixed=project(mul(L,Ln,8))[2]
    skew=(Ln[2]-beta**2*p)*L[1]-(L[2]-beta**2*ell)*Ln[1]
    return full,e0,q0,(mixed+skew,mixed-skew)
pairs=((2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5))

def br(x,y):return x[0]*y[1]-x[1]*y[0]
def delta(index):
    return [I if k==index else O for k in range(11)]
def rows():
    base=[differential(*delta(i)[:5])for i in range(5)]
    M=[r for r,*_ in base]
    assert all(not w for w in M[4][:14])
    scalars=high+[det([[r[0],r[1],r[i],r[k]]for r in M[:4]])for i,k in pairs]+[secant()]
    for x,w in zip(scalars,(9,17,18,21,25,36,37,38,39,40,38,39,40,40,56)):
        for i,t in enumerate(sh):yield w+t,[k*x for k in delta(i)]
    Bweights=[9,10,18,19,20,21,22,23,23,25,26,27,28,26,17,29]+[22+i+k for i,k in combinations((1,3,4,7),2)]
    assert len(Bweights)==22
    for r in range(2):
        for i,w in enumerate(Bweights):
            yield w+4*r,[O]*(5*r)+[col[i]for col in M]+[O]*(6-5*r)
    D=br(j,q);X=br(j,e)
    zero=differential(O,O,O,O,O)
    def term(k):
        _,en,qn,ro=base[k]if k<5 else zero
        _,er,qr,rr=base[k-5]if 5<=k<10 else zero
        z=I if k==10 else O
        p=I if k==1 else O
        tail=[z*j[i]-en[i]+qr[i]for i in range(2)]
        tail+=[ell*(z*j[2]-en[2])+s for s in rr]
        tail+=[z*D-br(en,q),z*D-br(e,qn),4*z*X-p*D,4*br(er,q)-p*D,br(j,qr)-br(j,en)]
        tail+=[4*z*(j[i]*e[2]-j[2]*e[i])-j[i]*s+j[2]*p*q[i]for i in (0,1)for s in ro]
        return tail
    for w,row in zip((10,11,33,33,33,33,37,37,21,39,39,40,40),zip(*(term(i)for i in range(11)))):
        yield w,row

def terminal(k):
    data=(folder/f'special_w{k}.txt').read_text(encoding='ascii').splitlines()
    n=7 if k==4 else 1
    assert tuple(map(int,data[0].split()))==(85,0,n) and len(data)==1+6*n
    matrices=[[list(map(int,data[1+j*n+i].split()))for i in range(n)]for j in range(6)]
    assert all(len(x)==n and all(0<=z<13 for z in x)for M in matrices for x in M)
    if k==4:
        for j,M in enumerate(matrices):
            assert M[0]==[int(i==j+1)for i in range(n)]
        C,D,F=matrices[:3]
        def commrow(A,B,i):
            return [sum((A[i][r]*B[r][j]-B[i][r]*A[r][j])for r in range(n))%13 for j in range(n)]
        J=[commrow(C,D,i)for i in range(1,7)]+[commrow(C,F,1)]
        total=0
        for m in permutations(range(n)):
            val=(-1)**sum(a>b for a,b in combinations(m,2))
            for i,j0 in enumerate(m):val*=J[i][j0]
            total+=val
        print('commutator determinant',total%13)
        assert total%13==11
    else:
        x=tuple(A[0][0]for A in matrices)
        assert x==(6,6,7,8,10,1)
        at=lambda z:int(z(*x))
        chi=at(gamma)
        right=sum(at(z)**13*x[-1]**(19-i)for i,z in enumerate(W))%13
        print('gamma,ell,endpoint right',chi,at(ell),right)
        assert (chi,at(ell),right)==(3,8,2)

def compare(k):
    ambient(k)
    expected=list(rows())
    assert len(expected)==222
    # Only the original input generator is imported, never the C++ eliminator.
    sys.path.insert(0,str(folder))
    import wfront168
    actual,targets,names=wfront168.setup(k,True)
    assert wfront168.SHIFT==sh and len(actual)==len(expected)
    count=[0,0]
    for i,((w,row),(g,data)) in enumerate(zip(expected,actual)):
        assert len(row)==11 and w==g,(i,w,g)
        ind=dict(data)
        assert len(ind)==len(data)
        assert all(0<=l<11 for l in ind)
        for idx,z in enumerate(row):
            assert ind.get(idx,O)==z,(i,idx)
            count[i>=165]+=len(z)
            assert all(sum(q*r for q,r in zip(e,wt))+sh[idx]<=w for e in z.monoms())
    assert targets[names.index('l2')]==(43,[(0,ell**2)])
    assert targets[names.index('g')][1]==[(0,gamma)]
    print('b=',k,'all 222 inputs and goal agree, terms',count,flush=True)
    terminal(k)
for k in (4,10):compare(k)
