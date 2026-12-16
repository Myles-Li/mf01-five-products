"""The k=1 endpoint and two low-weight moment tests in characteristic 13."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_ordinary27_zero import data_gen,prod,root,conv,wt
from flint import nmod_mat,nmod_poly,nmod_mpoly_ctx
from random import Random
from functools import lru_cache
if not __debug__:
    raise RuntimeError("enable assertions")

@lru_cache(None)
def data():
    T,F,L,j,E,q,P=data_gen(1)
    z,a,b,c,d,e,g=T.gens()
    o=0*z;I=z**0
    W=P[:8]
    H=root(P,16);C=root(H,8);V=prod(C,prod(C,C,7),7)
    cb=C[1]/2
    assert W[7]==z*z*e
    def col(y):
        x,r,s,t,m=y
        d=[o,r,cb*r,s,t]
        def f(n):
            return (2*(3-n)*H[n]*x+
                    sum(((n-2*i-6)*V[n-i]*d[i] for i in range(1,min(n+1,len(d)))),o))
        d.append(-f(5)/2)
        assert not f(5)
        endpoint=sum(((f(i)-2*(3-i)*x*H[i])*z**(15-i) for i in range(1,5)),o)
        endpoint-=sum((2*(3-i)*x*H[i]*z**(15-i)for i in range(5,16)),o)
        # Recurrence for the residual. The seventh coordinate is independent.
        R=prod(C,d,6)+[m]
        for n in range(8,15):
            R.append((sum(((7+n-2*i)*W[n-i]*R[i]for i in range(n-7,n)),o)-
                    sum((H[n-i]*f(i)for i in range(5)),o))/(n-7))
        res=[R[n]-conv(C,d,n) for n in range(7,11)]
        return [f(6),f(7),endpoint,R[14]], [res[0],res[1],res[3]-cb*res[2]]
    cols=[col([I if i==k else o for i in range(5)])for k in range(5)]
    D=[list(x)for x in zip(*(c[0]for c in cols))]
    assert D[-1][-1]==W[7]
    Emap=[list(x)for x in zip(*(c[1]for c in cols))]
    # q_1, q_2, q_3 on the seven polarized coordinates.
    Qmap=[
       [o,cb*cb-C[2],2*I,o,o,o,o],
       [o,-C[3],2*cb,2*I,o,o,o],
       [o,cb*C[4]-C[5],o,-2*cb*cb,o,-cb,2*I]
    ]
    return T,F,j,D,Emap,Qmap,(L,E,q,P,H,C)

# Coordinates of rr,rs,... are shared only on the off-diagonal rs.
qshape=[(1,i) for i in (0,1,2,3)]+[(2,i) for i in (0,2,3)]
dwt=[0,1,3,4,7];qwt=[dwt[i]+dwt[k] for i,k in qshape]
def build(j,D,B,Q,full=True):
    o=j[0]*0
    # Negative weight on first column is harmless. A shift of all weights is allowed.
    cw=[-3]+dwt+[3+x for x in qwt]+([11]+[7+x for x in qwt] if full else [])
    rw=[];A=[]
    def add(w,V):
        y=[o]*len(cw)
        for i,x in V:y[i]+=x
        A.append(y);rw.append(w)
    def segment(k,X):return list(enumerate(X,k))
    for k,w in enumerate([6,7,15,14]):add(w,segment(1,D[k]))
    for offs,shift in ([(6,3),(14,7)]if full else [(6,3)]):
        for group in [1,2]:
            G=[0,1,2,3] if group==1 else [4,2,5,6]
            for k,w in enumerate([6,7,15]):add(w+shift+dwt[group],[(offs+i,x)for i,x in zip(G,D[k][:4])])
    if full:add(18,segment(6,D[3][:4])+[(13,D[3][4])])
    for i,w in enumerate([7,8,10]):
        add(w,[(0,j[i])]+segment(1,[-2*v for v in B[i]])+segment(6,Q[i]))
        if full:
            add(w+4,[(2,j[i])]+segment(6,[-2*v for v in B[i][:4]])+[(13,-2*B[i][4])]+segment(14,Q[i]))
    return A,rw,cw
def dot(R,X):
    return [sum((h*k for h,k in zip(row,X)),X[0]*0)for row in R]

def raw(full=True):
    T,F,j,D,B,Q,aux=data()
    A,rw,cw=build(j,D,B,Q,full)
    for row,r in zip(A,rw,strict=True):
        for f,c in zip(row,cw,strict=True):
            assert all(sum(i*w for i,w in zip(m,wt))==r-c for m in f.monoms())
    return T,F,A,rw,cw


def reduce_system(A,rw,cw,piv):
    A=[r[:]for r in A];rw=rw[:];cw=cw[:]
    ir=list(range(len(rw)));ic=list(range(len(cw)))
    for ro,co in piv:
        i=ir.index(ro);k=ic.index(co)
        assert rw[i]==cw[k]
        m=int(A[i][k].to_dict()[(0,)*7])
        assert A[i][k]==m
        for n in range(len(rw)):
            if i==n or not A[n][k]:continue
            t=A[n][k]/m
            A[n]=[x-t*y for x,y in zip(A[n],A[i])]
        A.pop(i);rw.pop(i);ir.pop(i)
        for r in A:r.pop(k)
        cw.pop(k);ic.pop(k)
    return A,rw,cw
def narrow(full=True,scale=False):
 T,F,A,rw,cw=raw(full)
 if scale:
    z=T.gens()[0]
    for i in ([1,6,10,14,18]if full else [1,6,10]):
        cw[i]-=11
        for r in A:r[i]*=z**11
    for i in ([2,6,9,12,15]if full else [2,6,9]):
        rw[i]-=11
        assert all(not f%z**11 for f in A[i])
        A[i]=[f//z**11 for f in A[i]]
    piv=[(2,4),(6,9),(9,12)]
    if full:piv.extend([(12,17),(15,20)])
    piv.extend([(17,5),(18,13)] if full else [(10,5)])
 else:
    piv=[(17,8),(19,9),(21,12),(18,16),(20,17),(22,20)] if full else [(10,8),(11,9),(12,12)]
 A,rw,cw=reduce_system(A,rw,cw,piv)
 for row,r in zip(A,rw,strict=True):
    for f,c in zip(row,cw,strict=True):
        assert all(sum(i*w for i,w in zip(m,wt))==r-c for m in f.monoms())
 return T,F,A,rw,cw

def eval_direct():
    T,F,j,D,B,Q,aux=data()
    z,a,b,c,d,e,g=T.gens()
    L,E,q,P,H,C=aux
    for t in range(1,13):
        pt=[t]+[a*pow(t,k,13)%13 for k,a in enumerate([7,5,2,1,6,2],1)]
        assert not any(f(*pt)for f in F.values())
        X=[g*z**13,L[0],L[2],L[3],conv(H,H,26)-P[26]]
        v=[int(x(*pt)) for x in X]
        assert not any(x(*pt)for x in dot(D,v))
        assert [x(*pt)for x in dot(B,v)]==[x(*pt)for x in E]
        assert [x(*pt)for x in dot(Q,[v[i]*v[k]for i,k in qshape])]==[x(*pt)for x in q]
    print("Twelve actual high-row inputs checked (the quadratic quotient point scaled).")

def random_test():
    rand=Random(1802101)
    T=nmod_mpoly_ctx.get(('x',),13);X,=T.gens();I=X**0;O=0*I
    f=lambda:rand.randrange(13)
    unit=lambda:rand.randrange(1,13)
    def vec(n):return [f()for j in range(n)]
    def mk(M):return nmod_mat([[int(x)%13 for x in row]for row in M],13)
    def rank(M):return mk(M).rank()
    pos=total=0
    for _ in range(640):
        y=[1,unit(),*vec(3)]
        D=[]
        for i in range(4):
            w=vec(4 if i==3 else 3)
            D.append([-sum(a*b for a,b in zip(w,y[1:]))%13]+w+([0] if i!=3 else []))
        if rank(D)!=4:continue
        j=[unit()]+vec(2)
        A=[vec(5)for i in range(3)]
        K=[vec(7)for i in range(3)]
        h=[y[i]*y[k] for i,k in qshape]
        q=[a%13 for a in dot(K,h)]
        if not any(q):continue
        if not total%3:
            l=unit()
            for a,b,c in zip(j,A,q):
                b[0]=((a+l*l*c)*pow(2*l,-1,13)-sum(r*s for r,s in zip(b[1:],y[1:])))%13
        e=[a%13 for a in dot(A,y)]
        Z=[nmod_poly([a,-2*b,c],13)for a,b,c in zip(j,e,q)]
        good=Z[0].gcd(Z[1]).gcd(Z[2]).degree()>0
        assert (rank(build(j,D,A,K,True)[0])<21)==good
        assert (rank(build(j,D,A,K,False)[0])<13)==(rank([j,e,q])<3)
        total+=1;pos+=good
    print(total,"abstract maps checked against ordinary polynomial gcd;",pos,"with root")

if __name__=='__main__':
    for full in (False,True):
        T,F,A,rw,cw=raw(full)
        print('Full' if full else 'Det',len(A),len(cw),max(rw),sum(len(f)for row in A for f in row))
        for scale in (False,True):
            T,F,A,rw,cw=narrow(full,scale)
            print('Reduced',scale,len(A),len(cw),max(rw),sum(len(f)for row in A for f in row))
    eval_direct()
    random_test()
