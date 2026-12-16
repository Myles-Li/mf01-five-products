"""For fixed retained coefficients, test the six equations, the endpoint
difference and the common binary root on the remaining invariant subspace.
The last condition is only necessary for an actual five-gate polynomial.
"""
from fiber_actions import *
from centered_system import coeffs

def mat(rows,p=0):
    return nmod_mat(rows,p) if p else fmpq_mat(rows)
def restrict(actions,rel,p=0):
    # rel annihilates the desired columns, and its kernel is invariant.
    E,r=rel.rref()
    rows=E.tolist()[:r]
    piv=[next(i for i,y in enumerate(row) if y)for row in rows]
    free=[i for i in range(E.ncols()) if i not in piv]
    if not free:return []
    Z=[[0]*len(free) for _ in range(E.ncols())]
    for i,l in enumerate(free):Z[l][i]=1
    for i,q in enumerate(piv):Z[q]=[-rows[i][j]for j in free]
    C=mat(Z,p)
    assert (rel*C).rank()==0
    small=[]
    for A in actions:
        B=A*C
        V=B.tolist()
        M=mat([V[j]for j in free],p)
        assert C*M==B
        small.append(M)
    return small
def matrix_polynomial(a,b,point,acts):
    I=acts[0]**0
    O=I*0
    u,v,h=[I*c for c in point]
    P=[I,u,v,acts[0],h,*acts[1:]]
    n=33-a-b
    assert len(P)==n+1
    coeff=coeffs(a,b,31)
    Q=[I]
    for j in range(1,32):
        z=sum((Q[i]*coeff[j-i]for i in range(min(j,n+1))),O)
        if j<=n:Q.append(P[j]*(32-j)/32-z)
        else:P.append(z*32/(32-j))
    return P
def gate(P):
    I=P[0];O=I*0
    def root(X,d):
        S=[I]
        for i in range(1,d+1):S.append((X[i]-sum((S[j]*S[i-j] for j in range(1,i)),O))/2)
        return S
    S=root(P,16)
    B=root(S,8)
    def sq(X,j):return sum((X[k]*X[j-k]for k in range(max(0,j+1-len(X)),min(j+1,len(X)))),O)
    G={k:sq(S,k)-P[k] for k in range(17,30)}
    J={k:sq(B,k)-S[k]for k in range(9,14)}
    L=[]
    for i in range(4):L.append(G[20+i]-sum((L[j]*B[i-j]for j in range(i)),O))
    E={i:G[i]-sum((L[j]*B[i-20-j]for j in range(max(0,i-28),4)),O)for i in range(24,30)}
    c=B[1]/2
    assert all(h==O for h in (J[9],G[17],G[18],G[19],L[1]-c*L[0],E[25]-B[1]*E[24]))
    def pi(h,k):
        t=[h[k+i]-h[k]*B[i]for i in range(6)]
        return [t[2],t[3],t[5]-c*t[4]]
    j=[J[10],J[11],J[13]-c*J[12]]
    return j,pi(E,24),pi({i:sq(L,i) for i in range(6)},0)
def blocks(j,e,l,p=0):
    rows=[]
    O=j[0]*0
    for a,b,c in zip(j,e,l):
        for X in [(a*4,b*(-4),c,O),(O,a*4,b*(-4),c)]:
            rows.extend([sum(line,[]) for line in zip(*(m.tolist()for m in X))])
    return mat(rows,p)
def inspect(a,b,point,p=0):
    _,n,acts,K=at(a,b,point,p)
    hist,rel=closure(acts,K,p)
    acts=restrict(acts,rel,p)
    if not acts:return n,0,0,0
    assert all(A*B==B*A for A in acts for B in acts)
    P=matrix_polynomial(a,b,point,acts)
    N=P[0].ncols()
    col=gate(P)
    G=sum(P[1::2],P[0]*0)
    # Stable image im(G^N) has dimension rank(G^N).
    G=G**N
    r=G.rank()
    if not r:return n,N,0,0
    # At a common eigenvalue of the commuting operators the six rows
    # vanish on a column (s^3,s^2t,st^2,t^3). Restrict to 4 copies of im(G^N).
    A=blocks(*col,p)
    Z=G*0
    D=mat([sum(line,[])for i in range(4) for line in zip(*[(G if j==i else Z).tolist()for j in range(4)])],p)
    return n,N,r,4*r-(A*D).rank()
def selfcheck():
    for p in (0,103):
        I=mat([[1,0],[0,1]],p);O=I*0
        assert blocks([I,O,O],[O,O,O],[O,I,O],p).rank()==8
        assert blocks([I,O,O],[O,I,O],[O,O,O],p).rank()==6
        assert blocks([I,O,O],[I,O,I],[O,O,I*4],p).rank()==6
    for a,b in cases:
        i,j=(12,20) if a<=12 else (16,16)
        P=coeffs(i+1,j+1,7)
        out=inspect(a,b,tuple(P[t]%103 for t in (1,2,4)),103)
        print(a,b,out,flush=True)
        assert out[1]>0 and out[2]==0
    # This auxiliary family has an actual five-gate witness (x-1)^32.
    P=coeffs(1,33,7)
    for b in (25,26):
        out=inspect(1,b,tuple(P[t]%103 for t in (1,2,4)),103)
        print('positive example',1,b,out,flush=True)
        assert out[2]>0 and out[3]>0
if __name__=='__main__':selfcheck()
