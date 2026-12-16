"""Square reduction with repeated endpoint roots in the 12,14 problem."""
from square168 import *

def inv(f,Z):
    u,v=f,Z;x,y=I,O
    while v:
        q=u//v
        u,v=v,u-q*v
        x,y=y,x-q*y
    assert u.is_constant() and u
    return x/u(0,0)
def echelon(M,Z,n):
    M=[list(row) for row in M]
    p=0;piv=[]
    for i in range(n):
        z=next((j for j in range(p,len(M))if M[j][i]),None)
        if z is None:continue
        M[p],M[z]=M[z],M[p]
        d=inv(M[p][i],Z)
        M[p]=[(d*x)%Z for x in M[p]]
        for z in range(len(M)):
            if z!=p:M[z]=[(x-M[z][i]*y)%Z for x,y in zip(M[z],M[p])]
        piv.append(i);p+=1
    out=[]
    for j in range(n):
        if j not in piv:
            x=[O]*n;x[j]=I
            for k,i in enumerate(piv):x[i]=-M[k][j]
            out.append(x)
    return out
def two(m,d):
    n=13-m
    W=[I*(-1)**j*comb(n,j)for j in range(n+1)]
    D=[I,-a]if d==2 else[I]
    S=mult(W,D)+[O]*(m+d)
    f,J,B,gate=Sgate(S)
    print("single",m,d,f.factor())
    if (m,d)==(6,2):assert f==12*(a*a+2*a+7)*(a-1)**5
    if (m,d)==(7,2):assert f==6*(a-2)*a**6
    if (m,d)==(6,3):assert f==7*I;return
    if (m,d)==(7,3):assert not f
    Z=a*a+2*a+7 if m==6 else a-2 if d==2 else a
    assert not f%Z
    z=2*(m+d)-(13 if d==2 else 16)
    A=[comb(n-1+i,i)*I for i in range(m)]
    cols=[mult(W,A[::-1])]
    for y in range(z,m):
        cols.append(mult(W,[O]*(m-y-1)+[I]+[O]*y))
    X,Y=[[u%Z for u in row] for row in zip(*(gate(c,True)for c in cols))]
    V=echelon([X,Y],Z,len(cols))
    print("Z,X,Y,K",Z,X,Y,V)
    assert len(V)==(8-m if d==2 else 2)
    if d==3:return
    v=V[0]if len(V)==1 else [u+b*w for u,w in zip(*V)]
    L,E,Q=[[x%Z for x in q]for q in gate([dot(v,h)for h in zip(*cols)])]
    det=dot(J,minors(E,Q))%Z
    def minor(x,y):return x[0]*y[1]-x[1]*y[0]
    R=(minor(J,Q)**2-4*minor(J,E)*minor(E,Q))%Z
    print("det,R",det,R)
    if len(V)==2:
        assert det.degrees()[1]==3 and R.degrees()[1]==4
        assert det.resultant(R,1)%Z==5*a+8
        print("res",det.resultant(R,1)%Z)
    else:assert det==12*I
def shift(X,u):
    return [sum(x*comb(i,j)*u**(i-j)for i,x in enumerate(X)if i>=j)for j in range(len(X))]
def xp(k,z):return [I*comb(k,i)*z**(k-i)for i in range(k+1)]
def crt(v,w,f,g):
    y=shift(f,1)
    h=[(g[i]if i<len(g)else O)-(y[i]if i<len(y)else O)for i in range(w)]
    u=mult(h,[I*(-1)**i*comb(v+i-1,i)for i in range(w)])[:w]
    ans=(f+[O]*(v-len(f)))+shift(u,-1)
    assert ans[:len(f)]==f and shift(ans,1)[:w]==g+[O]*(w-len(g))
    return ans[::-1]
def co(v,w,H,T,D,s):
    def col(f):return crt(v,w,f,[])if s==0 else crt(w,v,[],f)
    return [col(([O]*(2*v-i)+mult(xp(2*w,2*s-1),mult(D,D)))[:v])for i in H]
def both(h):
    v=6+h;w=8
    D=[-a,I] if h==1 else[I]
    C=[crt(v,w,[I],[])]+co(v,w,[8,9,13]if h==1 else range(9,14),0,D,0)+co(w,v,[9,10,13],0,shift(D,1),1)
    S=mult(xp(w,-1),D)[::-1]+[O]*v
    f,J,B,gate=Sgate(S)
    print('both',h,f.factor())
    Z=a*a+9*a+10 if h==1 else a
    assert not f%Z
    M=[[x%Z for x in row]for row in zip(*[c[:-13]+list(gate(c[-13:],True))for c in C])]
    V=echelon(M,Z,len(C))
    print("V",V)

    if h==2:
        assert not f
        assert V==[[I*c for c in u]for u in [[11,1,10,3,9,1,0,0,0],[0,12,12,8,6,0,1,0,0],[0,0,4,2,8,0,0,1,0],[11,1,10,3,9,0,0,0,1]]]
        return
    assert f==12*(a*a+9*a+10)*a**5
    assert V==[[3*a+5,11*a+3,6*I,2*a+9,I,O,O],[3*a+10,9*a+8,5*a+6,10*a+5,O,I,O],[O,O,O,12*I,O,O,I]]
    def project(z):
        G=[dot(z,h)%Z for h in zip(*C)][-13:]
        L,E,Q=[[x%Z for x in q]for q in gate(G)]
        det=dot(J,minors(E,Q))%Z
        def minor(x,y):return x[0]*y[1]-x[1]*y[0]
        R=(minor(J,Q)**2-4*minor(J,E)*minor(E,Q))%Z
        return L,E,Q,det,R
    p0,p1,p2=map(project,V)
    assert p2[0]==[O]*4
    assert p0[0][0]==a+2
    assert minors(J,p2[1])[2]%Z==5*a+9
    assert minors(p2[1],p0[2])[2]%Z==6*a+6
    for i,r in [(2,10*I),(3,12*a+4),(5,9*a+3),(6,11*a+8)]:
        K=echelon(M+[[I*(j==i)for j in range(len(C))]],Z,len(C))
        assert len(K)==2
        if i in [2,5]:
            assert K[1]==V[2]
        *_,det,R=project([u+b*w for u,w in zip(*K)])
        assert (det.degrees()[1],R.degrees()[1])==((1,2)if i in [2,5]else(3,4))
        assert det.resultant(R,1)%Z==r
        print("deleted",i,"directions",K,"res",r)
def check_roots():
    # Single-endpoint sqrt expansion squared through degree 16, high residual bound.
    z=Poly([0,1],13)
    for v,m in [(7,1),(8,2)]:
        H=[z**0,z**0]
        for j in range(2,v+1):
            H.append(((z if j==2 else 0)-sum(H[i]*H[j-i]for i in range(1,j)))/2)
        A=mult(H,H)
        for j in range(2*v+1):
            q=(j==0)+2*(j==1)+(z if j==2 else 0)+2*(j==13)+4*(j==14)+(2*z if j==15 else 0)
            assert not (A[j]-q)%(z**m)
    print("13th power corrections checked")
if __name__=='__main__':
    tails()
    check_roots()
    for m in (6,7):
        for d in (2,3):
            two(m,d)
    S=mult(xp(9,-1),[I])[::-1]+[O]*7
    assert Sgate(S)[0]==6*I
    both(1)
    both(2)
