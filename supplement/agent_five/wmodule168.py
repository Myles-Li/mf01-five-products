"""Relative-weight Hilbert rows at a=b=0, finite target chart."""
import os,ctypes,sys
if os.name=="nt":ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from parallel_line168 import *
from collections import defaultdict
R6=nmod_mpoly_ctx.get(tuple("cdfhvu"),13)
c,d,f,h,v,u=R6.gens();O=c*0;I=O+1
W=(3,4,5,6,7,13)
def degree(m):return sum(x*y for x,y in zip(W,m))
def wt6(p):
    if not p:return -1000
    w=degree(p.monoms()[0])
    assert all(degree(m)==w for m in p.monoms())
    return w
def ints(z):return tuple(map(int,z))
def key(i):return tuple(int(i==j)for j in range(6))
def add(m,t):return tuple(x+y for x,y in zip(m,t))
def divide(m,i):
    assert m[i]
    return tuple(x-(j==i)for j,x in enumerate(m))

def standard(A):
    N=A.shape[1]
    M=nmod_mat((A%13).tolist(),13)
    V,r=M.rref()
    P=V.tolist()[:r]
    piv=[next(i for i,y in enumerate(t)if y)for t in P]
    cols=[i for i in range(N)if i not in piv]
    out=np.zeros((N,len(cols)),np.int32)
    if piv:out[piv,:]=(-np.array(P,np.int32)[:,cols])%13
    for i,j in enumerate(cols):out[j,i]=1
    return cols,out
class Cone:
    def __init__(self,S,D):
        self.S=defaultdict(list)
        for p in S:
            if p:self.S[wt6(p)].append(p)
        self.K=[[key(-1)]]
        self.M={}
        self.D=D
        for j in range(1,D+1):self.step(j)
        self.parents=[]
        for k in range(D+1):
            pools=[[] for _ in W]
            lookup=[{m:j for j,m in enumerate(self.K[k-w])}if k>=w else {}for w in W]
            for j,m in enumerate(self.K[k]):
                if not k:break
                for i,x in enumerate(m):
                    if x and divide(m,i)in lookup[i]:
                        pools[i].append((j,lookup[i][divide(m,i)]));break
                else:raise AssertionError
            self.parents.append([(i,*zip(*pool))for i,pool in enumerate(pools)if pool])
    def n(self,j):
        return len(self.K[j])if j>=0 else 0
    def step(self,j):
        K=self.K
        pools=[[(add(t,key(i)))for t in K[j-w]]if j>=w else []for i,w in enumerate(W)]
        u=sorted(set(sum(pools,[])),reverse=True)
        idx={m:i for i,m in enumerate(u)}
        obj=[[idx[m]for m in L]for L in pools]
        A=[]
        for r,s in combinations(range(6),2):
            w=j-W[r]-W[s]
            if w<0 or not self.n(w):continue
            a=np.zeros((self.n(w),len(u)),dtype=np.int32)
            a[:,obj[r]]+=self.M[w,s]
            a[:,obj[s]]-=self.M[w,r]
            A.append(a)
        if self.S[j]:
            def reduce(m,j):
                t=np.ones(1,np.int32)
                l=0
                for i,x in enumerate(m):
                    for _ in range(x):
                        if l+W[i]==j:return i,t
                        t=t@self.M[l,i]%13
                        l+=W[i]
                raise ValueError(m)
            a=np.zeros((len(self.S[j]),len(u)),np.int32)
            for k,p in enumerate(self.S[j]):
                for m,z in p.terms():
                    i,t=reduce(ints(m),j)
                    a[k,obj[i]]+=int(z)*t
            A.append(a)
        if A and u:cols,Q=standard(np.vstack(A))
        else:cols,Q=list(range(len(u))),np.eye(len(u),dtype=np.int32)
        self.K.append([u[k]for k in cols])
        for i,w in enumerate(W):
            if j>=w:self.M[j-w,i]=Q[obj[i],:]
    def val(self,p):
        if not p:return None
        e=wt6(p)
        t=np.zeros(self.n(e),np.int32)
        for z,q in p.terms():
            V=np.ones(1,np.int32)
            k=0
            for i,x in enumerate(ints(z)):
                for _ in range(x):
                    V=V@self.M[k,i]%13;k+=W[i]
            assert k==e;t+=int(q)*V
        return e,[np.array([t%13],np.int32)]
    def act(self,val,d):
        e,T=val
        while len(T)<=d:
            l=len(T)
            a=np.zeros((self.n(l),self.n(l+e)),dtype=np.int32)
            for i,u,r in self.parents[l]:
                a[u,:]=(T[l-W[i]][r,:]@self.M[l-W[i]+e,i])%13
            T.append(a)
        return T[d]
    def module(self,shift,rels):
        Q=[]
        for row in rels:
            ids=[wt6(p)+z for z,p in zip(shift,row)if p]
            if not ids or ids[0]>self.D:continue
            assert len(set(ids))==1,ids
            Q.append((ids[0],[self.val(p)for p in row]))
        dims=[]
        for d in range(self.D+1):
            S=[]
            for e,row in Q:
                if not self.n(d-e):continue
                S.append(np.hstack([self.act(t,d-e)if t is not None else np.zeros((self.n(d-e),self.n(d-k)),np.int32)for t,k in zip(row,shift)]))
            r=nmod_mat(np.vstack(S).tolist(),13).rank()if S else 0
            dims.append(sum(self.n(d-z)for z in shift)-r)
        return dims

def top(aug=True):
    R,W0,H,G,j,F,M,coef=columns(True)
    R,F,j,e,q,A,B,C=raw()
    def at(p):return p.compose(O,O,c,d,f,h,v,u,O)
    S=[at(x)for x in F[:3]+F[4:]]
    if aug:
        M=[tuple(at(x)for x in z)for z in mats()[:8]]
        for k in indices[6:]:S.append(det([M[i]for i in k]))
    J=list(map(at,j));E=list(map(at,e));q=[2*at(x)for x in q]
    H=list(map(at,H));G=list(map(at,G));B=root(H,8)
    L=[G[20],O,G[22]-B[2]*G[20]]
    L.append(G[23]-conv(B,L,3))
    l=L[0]
    Q=[conv(L,L,k)-l*l*B[k]for k in range(6)]
    assert Q[2]==l*q[0]and Q[3]==l*q[1]
    return S,J,E,q+[Q[5]],l
def report(label,V):
    print(label,"peak",max(V),"totals",[(d,sum(V[:d+1]),V[d])for d in range(40,len(V),10)],flush=True)

def budget(label,V,Ds):
    A=np.cumsum(V).tolist()
    print(label,"threshold, width, determinant ceiling",
          [(d,A[d],sum(A[:d])//2)for d in Ds],flush=True)
def systems(J,E,q,l):
    Q=[l*q[0],l*q[1],q[2]]
    X=[];D=[];Y=[]
    pair=list(combinations(range(3),2))
    for k,(i,j)in enumerate(pair):
        x=J[i]*E[j]-J[j]*E[i]
        qq=q if k==0 else Q
        y=E[i]*qq[j]-E[j]*qq[i]
        d=J[i]*qq[j]-J[j]*qq[i]
        X.append(x);Y.append(y);D.append(d)
    T=X[0]*Q[2]+l*(J[2]*Y[0]-E[2]*D[0])
    Z=l*D[0]**2-4*X[0]*Y[0]
    assert wt6(T) in [82,-1000] and wt6(Z) in [86,-1000]
    yield 'scalar',(0,),[(T,),(Z,)]
    wrows=[];rrows=[]
    for k,(x,y,d)in enumerate(zip(X,Y,D)):
        wrows.extend([(-y,d),(l*d if not k else d,-4*x)])
        rrows.extend([(-x if not k else -l*x,d),(-l*d,4*y)])
    yield 'w',(0,16),wrows
    yield 'r',(0,4),rrows
    wr=[(-E[i],J[i],q[i])for i in (0,1)]+[(-l*E[2],l*J[2],q[2])]
    wr.extend([(a,b,O)for a,b in wrows]+[(a,O,b)for a,b in rrows])
    yield 'wr',(0,16,4),wr
    w2=[(Q[i],-4*E[i],4*J[i])for i in range(3)]
    w2.extend([(a,b,O)for a,b in wrows]+[(O,a,b)for a,b in wrows])
    yield 'w2',(0,16,32),w2

if __name__=='__main__':
    S,J,E,q,l=top()
    T=Cone(S,120)
    report("high",list(map(len,T.K)))
    for name,sh,R in systems(J,E,q,l):
        V=T.module(sh,R)
        report(name,V)
        budget(name,V,(70,80,90,100,110,120))

