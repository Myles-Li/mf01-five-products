"""Independent merged chart differential rows and projection, char 13."""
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
from itertools import combinations
folder=Path(__file__).resolve().parents[1]/'agent_cross'
def cv(A,B,j):
    return sum((A[i]*B[j-i]for i in range(max(0,j-len(B)+1),min(j+1,len(A)))),O)
def prod(A,B,n):
    return [cv(A,B,j)for j in range(n+1)]
def powr(A,k,n):
    V=[I]
    while k:
        if k%2:V=prod(V,A,n)
        k//=2
        if k:A=prod(A,A,n)
    return V
def br(x,y):return x[0]*y[1]-x[1]*y[0]
def cross(x,y):return [br(x[i+1:]+x[:i],y[i+1:]+y[:i])for i in range(3)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cutlow(H,Z):
    W=prod(H,H,6)
    B=powr(H,7,5)
    p,s,r=Z
    beta=B[1]/2
    Y=[O,p,3*beta*p,s,r,O,O,O]
    C=[O]
    def eq(j):
        return sum(((7-j+2*i)*W[i]*Y[j-i]for i in range(max(0,j+1-len(Y)),min(j,6)+1)),O)-cv(H,C,j)
    for j in range(1,5):
        C.append(eq(j))
        assert not eq(j)
    Y[5]=-eq(5)/2
    L=[]
    for i in range(5):L.append(Y[i+1]-cv(B,L,i))
    Y[6]=cv(B,L,5)
    assert L[1]==beta*L[0] and not eq(5)
    r6=eq(6);C+=[O,r6]
    r7=eq(7)
    return [r6,r7],Y,C[:5],L

def ambient(H0):
    global W,P,H,B,G,J,j,V,beta
    W=prod(H0,H0,6)+[v]
    P=W+[O]*5+[-u*f for f in W]+[O]*12
    H=powr(P,7,16)
    for i in range(13,17):H[i]-=a**13*H[i-13]
    B=powr(P,10,8)
    assert prod(B,B,8)==H[:9] and prod(H,H,16)==P[:17]
    G=[cv(H,H,i)-P[i]for i in range(33)]
    J=[cv(B,B,i)-H[i]for i in range(9,14)]
    beta=B[1]/2
    j=[J[1],J[2],J[4]-beta*J[3]]
    V=[I,W[1],W[3]-beta*W[2]]
def proj(A):
    return [A[i]-A[0]*B[i]for i in (2,3)]+[A[5]-beta*A[4]-A[0]*(B[5]-beta*B[4])]
def drop(A):return [A[i]-V[i]*A[0]for i in (1,2)]
def layer(Z):
    low,Y,C,K=cutlow(H,Z)
    def eq(n):
        return sum(((7-n+2*i)*W[i]*Y[n-i]for i in range(max(0,n+1-len(Y)),min(n,7)+1)),O)-cv(H,C,n)
    for i in range(8,15):
        Y.append(-eq(i)/(7-i))
        assert not eq(i)
    psi=-Y[14]
    rows=low+[eq(i) for i in range(15,21)]
    actual=[v*w+(psi*W[i-7]if i>=7 else O)for i,w in enumerate(Y)]
    assert actual[14]==0
    rows.extend([C[4]*H[16]-actual[13],2*C[4]*H[15]-actual[12]])
    A=proj([Y[5+i]-cv(B,K,i+4)for i in range(6)])
    e=[v*x+psi*y for x,y in zip(A,V)]
    q=proj(prod(K[:4],K[:4],5))
    return rows,Y,C,psi,e,q,A
def weight(f):
    W0={sum(k*z for k,z in zip(m,wt))for m in f.monoms()}
    assert len(W0)==1
    return W0.pop()

def audit_chart(m,tag,cap):
    global O,I,a,v,u,wt
    names={1:'adfhvu',2:'arbfhvu',4:'abscrdvu',0:'abcdfhvu'}[m]
    R=T.get(tuple(names),13)
    vars=dict(zip(names,R.gens()))
    a,v,u=[vars[k]for k in 'avu']
    O=a*0;I=a**0
    wt=tuple(dict(a=1,b=2,c=3,d=4,f=5,h=6,s=2,r=3 if m==4 else 1,v=7,u=13)[k]for k in names)
    H0=[I]+[vars.get(k,O)for k in 'abcdfh']
    if m:
        ell=5-m
        Z=[I if m==4 else O, vars.get('s',I if m==2 else O),vars.get('r',I)]
        for k in (6,7):
            target=k-ell
            assert H0[target]==O
            H0[target]=-cutlow(H0,Z)[0][k-6]/(7+2*k-3*ell+(7 if k==6 else 0))
        assert not any(cutlow(H0,Z)[0])
    ambient(H0)
    if m:
        rows,Y,C,psi,e,q,A=layer(Z)
        D=G[19+ell]
        assert not any(rows[:2])
        F=[J[0],*G[17:20]]+[G[19+i]-D*Y[i]for i in range(1,7)]
        F+=rows[2:8]+[v*H[16]-D*C[4],v*G[26]-D*psi]+rows[8:]
        # Ordinary x-derivative identity (6), printed in decreasing degree.
        P0=[(1+2*(16-j))*h0 for j,h0 in enumerate(H)]
        Y1=[(14-j)*f for j,f in enumerate(Y)]
        row6=[cv(P0,Y,n)-cv(H,Y1,n) for n in range(31)]
        for i,c0 in enumerate(C):
            row6[i]+=c0
            row6[i+13]-=u*c0
            row6[i+26]+=G[26]*c0
        assert not any(row6[:14])
        F+=row6[14:]

        if m==2:
            assert q==[O,O,2*Z[2]-5*a/4]
            x,y=drop(A); h1,h2=drop(j)
            F+=[dot(j,cross(e,q)),q[2] if 'flat'in tag else 4*x*x*h2-4*x*y*h1+q[2]*h1*h1]
        if m==4:
            X,Y,Z=map(drop,(j,A,q))
            F+=[br(X,Z)**2-4*br(X,Y)*br(Y,Z),dot(j,cross(e,q)),v**2*br(j,q)**2-4*br(j,e)*br(e,q),a]
        F=[p for p in F if p and weight(p)<=cap]
    else:
        Z=[G[k]for k in (20,22,23)]
        rows,Y,C,psi,_,_,_=layer(Z)
        M=list(map(list,zip(*[layer(q)[0]for q in ((I,O,O),(O,I,O),(O,O,I))])))
        assert all(x==dot(r,Z)for x,r in zip(rows,M))
        t=cross(*M[:2])
        F=[J[0],*G[17:20],G[21]-3*beta*G[20],G[24]-Y[5],G[25]-Y[6],v*H[16]-C[4],v*G[26]-psi,*rows[:2],*cross(t,Z)]
        for y in M[2:]:
            p=dot(t,y)
            assert p
            for x in (a,v,u):
                while not p%x:
                    q=p//x
                    assert q*x==p
                    p=q
            F.append(p)
        _,_,_,_,e,q,A=layer(t)
        X,Y,Z=map(drop,(j,A,q))
        F+=[dot(j,cross(e,q)),br(X,Z)**2-4*br(X,Y)*br(Y,Z),sum(z**13*u**(7-i)for i,z in enumerate(W)),G[20]]
    print(tag,len(F),sum(map(len,F)))
    with (folder/tag).open()as f:
        line=[int(a0)for a0 in next(f).split()]
        assert line==([13,len(F)]if m else [25])

        for idx,p in enumerate(F):
            deg,n=map(int,next(f).split())
            assert deg==weight(p) and n==len(p),(idx,deg,n,weight(p),len(p))
            dic={}
            for i in range(n):
                *q,k=map(int,next(f).split())
                if not m:q=[q[-1]]+q[:-1]
                q=(deg-sum(x*y for x,y in zip(q,wt[1:])),*q)
                assert min(q)>=0 and q not in dic and 0<k<13
                dic[q]=k
            assert p==R.from_dict(dic),idx
        assert not f.read().strip()
for mode,k,tag in [(1,37,'1'),(2,33,'2'),(2,33,'2flat'),(4,47,'4azero')]:
    audit_chart(mode,'u168_'+tag+'.txt',k)
audit_chart(0,'hchart.txt',0)
print('All five files agree coefficient by coefficient.')
