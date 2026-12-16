"""First mixed-characteristic obstruction near M=D^2 in the balanced family."""
from frob13 import *
from math import comb
def conv(A,B,n):
    return sum(A[i]*B[n-i] for i in range(max(0,n+1-len(B)),min(len(A),n+1)))
def product_poly(X,Y):
    return [conv(X,Y,i)for i in range(len(X)+len(Y)-1)]
def square_obst(a,b,c,inf=False,z=1):
    one=a*0+1;o=0*a
    # ascending D, reversed B
    D=[c,b,a,one]
    M=product_poly(D,D)
    S=D[::-1]+[o]*13
    B=[one]
    for i in range(1,9):B.append((S[i]-sum(B[j]*B[i-j]for j in range(1,i)))/2)
    J=[conv(B,B,j)-S[j] for j in range(9,14)]
    u=B[1]/2
    j=[J[1],J[2],J[4]-u*J[3]]
    E=[one,M[5],M[3]-u*M[4]]
    # c^26 / (D^2), as a series through x^12 (common unit on c!=0).
    inv=[one]
    for i in range(1,13):
        inv.append(-sum(M[k]*c**(2*k-2)*inv[i-k]for k in range(1,min(i,6)+1)))
    V=[inv[i]*c**(24-2*i) for i in range(13)]
    K=[sum(M[i-2*t]*((-1)**(13-t)*comb(13,t)//13)*z**(6-t) for t in range(1,7) if 0<=i-2*t<=6) for i in range(13)]
    if inf:
        V=[v+(c**22*M[i]if i<7 else o)for i,v in enumerate(V)]
        K=[o]*12+[one]
        if inf=='pair':V=[o]*11+[one,o]
        E=[]
    def proj(G):
        L=[]
        for i in range(4):
            L.append(G[12-i]-sum(L[k]*B[i-k]for k in range(i)))
        D=G[7]-sum(L[i]*B[5-i]for i in range(4))
        C=G[8]-sum(L[i]*B[4-i]for i in range(4))
        if inf:
            low=[G[i]-sum(L[k]*B[12-i-k]for k in range(4)if 0<=12-i-k<=8)-C*B[8-i]for i in (6,5,4,3)]
            E.append([low[0],low[1],low[3]-u*low[2]])
        return [L[1]-u*L[0],D-B[1]*C],L
    if inf=='direct':return J[0],j,E,proj,V
    P,X=proj(V);Q,Y=proj(K)
    def last(L):
        q=[conv(L,L,k)-L[0]*L[0]*B[k]for k in range(6)]
        return [q[2],q[3],q[5]-u*q[4]]
    return J[0],j,E,P,Q,X,Y,last
def inf_curves():
    T=nmod_mpoly_ctx.get(('t',),13)
    t,=T.gens();one=t*0+1
    yield one,t,-(one+2*t)/7
    yield 2+t,1+2*t,t
def curves():
    T=nmod_mpoly_ctx.get(('t',),13)
    x,=T.gens();one=x*0+1
    for a,b in [(-3*one,x),(x,-(x*x+10*x+2)/2),(2*x-1,x*x-2*x),(x-2,1-2*x)]:
        yield a,b,-1-a-b
def gcd(f,g):
    return f.gcd(g)
def parallel(A,B):
    return [A[0]*B[i]-A[i]*B[0]for i in (1,2)]
def tests(a,b,c):
    F,j,E,P,Q,X,Y,last=square_obst(a,b,c)
    assert not F
    h=P[0]*Q[1]-P[1]*Q[0]
    le=parallel(E,j)
    u=h;v=h;w=h
    for i in (0,1):
        L=[r*Q[i]-s*P[i]for r,s in zip(X,Y)]
        G=last(L)
        x,y=parallel(E,G)
        u=u.gcd(x).gcd(y)
        v=v.gcd(x*le[1]-y*le[0])
        w=w.gcd(P[i]).gcd(Q[i])
    k=h.gcd(le[0]).gcd(le[1])
    return [h,v,u,k,w]
if __name__=='__main__':
    for a,b,c in curves():
        print(a,b,c)
        for f in tests(a,b,c):print(f.factor())

def determinant(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*t*determinant([r[:i]+r[i+1:]for r in M[1:]])for i,t in enumerate(M[0]))
def quad_obst(a,b,t,Z,chart=None,shift=0):
    # a,b are the two coefficients of D=x^2+ax+b, U=x^2+t
    one=0*a+1;o=0*a
    D=[b,a,one]
    M=product_poly([t,o+shift,one],product_poly(D,D))
    S=D
    for _ in range(7):S=product_poly(S,[t,o+shift,one])
    B=[one]
    for i in range(1,9):B.append((S[16-i]-sum(B[j]*B[i-j]for j in range(1,i)))/2)
    J=[conv(B,B,j)-S[16-j]for j in range(9,14)]
    u=B[1]/2
    j=[J[1],J[2],J[4]-u*J[3]]
    E=[one,M[5],M[3]-u*M[4]]
    def proj(P):
        G=P[:]+[o]*max(0,16-len(P))
        for i in range(len(G)-1,15,-1):
            h=G[i]
            if not h:continue
            for k in range(17):G[i-k]-=S[16-k]*h
        L=[]
        for i in range(4):
            L.append(G[12-i]-sum(L[k]*B[i-k]for k in range(i)))
        d=G[7]-sum(L[i]*B[5-i]for i in range(4))
        c=G[8]-sum(L[i]*B[4-i]for i in range(4))
        projlow=[G[i]-sum(L[k]*B[12-i-k]for k in range(4)if 0<=12-i-k<=8)-c*B[8-i]for i in (6,5,4,3)]
        return [G[15],G[14],G[13],L[1]-u*L[0],d-B[1]*c],L,[projlow[0],projlow[1],projlow[3]-u*projlow[2]]
    def last(L):
        q=[conv(L,L,k)-L[0]*L[0]*B[k]for k in range(6)]
        return [q[2],q[3],q[5]-u*q[4]]
    def variation(t):
        return [o if i%2 or i==0 else comb(13,i//2)//13*t**(13-i//2) for i in range(25)]
    V=[x-y for x,y in zip(variation(-Z*Z),variation(t))]
    A=[o]*26+[one]
    P=[A,[o]+A,[o]*13+[one],[o]*13+M,product_poly(V,M)]
    if chart=='affine':
        assert t==-one
        Q=[o]*16
        for i in range(15,-1,-1):Q[i]=S[i+1]-(Q[i+1]if i<15 else o)
        assert Q[0]==S[0]
        A[0]=-one
        P[1]=[o]+A
        P[3]=[-x for x in M]+[o]*6+M
        P[-1]=Q
    if chart=='direct':return J[0],j,E,S,M,proj,last
    F,L,El=zip(*(proj(h)for h in P))
    if chart=='affine':return J[0],j,El,[list(r)for r in zip(*F)],L,last
    return J[0],j,E,[list(r)for r in zip(*F)],L,last
def quad_lambda(F):
    return [[(-1)**(j+i)*determinant([r[:i]+r[i+1:]for r in F[:j]+F[j+1:]])for i in range(5)]for j in range(5)]
def quad_delta(j,E,L,last,lm):
    G=last([sum(v*l[i]for v,l in zip(lm,L))for i in range(4)])
    return determinant([j,E,G])

