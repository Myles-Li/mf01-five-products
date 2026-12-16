"""k=1. Auxiliary columns forcing the low-degree moment equations on boundary fibres."""
from terminal180 import data,raw,build,qshape,dot,wt,nmod_mat,nmod_poly,Random,nmod_mpoly_ctx,root,prod
from lastgate import forms
from math import comb

def augment(M,rw,cw,full,gamma,r):
    rw=list(rw);cw=list(cw);M=[list(row)for row in M]
    slots=[(1,2),(6,7),(10,8)]
    if full:slots.extend([(14,15),(18,16)])
    for i,j in slots:
        assert cw[j]==cw[i]+1
        cw.append(cw[i]-19)
        for line in M:line.append(0*r)
        for v,t in [(i,gamma),(j,r)]:
            line=[0*r]*len(cw)
            line[v]=r*0+1
            line[-1]=-t
            M.append(line);rw.append(cw[v])
    remove=[2,6,9]+([12,15]if full else [])
    assert [rw[k]for k in remove]==([15,19,21,23,25]if full else [15,19,21])
    for k in reversed(remove):M.pop(k);rw.pop(k)
    return M,rw,cw

def anchored(full=False):
    T,F,M,rw,cw=raw(full)
    z,a,b,c,d,e,g=T.gens()
    L=data()[-1][0]
    M,rw,cw=augment(M,rw,cw,full,g*z**13,L[0])
    for row,i in zip(M,rw,strict=True):
        for f,j in zip(row,cw,strict=True):
            assert all(sum(x*y for x,y in zip(m,wt,strict=True))==i-j for m in f.monoms())
    assert max(i-j for row,i in zip(M,rw,strict=True)for f,j in zip(row,cw,strict=True) if f)==20
    assert sum(len(f)for row in M for f in row)==(7499 if full else 4113)
    return T,F,M,rw,cw

def abstract():
    rand=Random(172180)
    def u():return rand.randrange(1,13)
    def vec(n):return [rand.randrange(13) for _ in range(n)]
    def rank(M):return nmod_mat([[int(x)%13 for x in row]for row in M],13).rank()
    pos=total=0
    for _ in range(370):
        y=[u(),u(),*vec(3)]
        D=[]
        for i in range(4):
            row=vec(4 if i==3 else 3)
            D.append([(-sum(a*b for a,b in zip(row,y[1:]))*pow(y[0],-1,13))%13]+row+([0]if i!=3 else []))
        if rank([l[2:4]for l in D[:2]])<2 or not D[3][4]:continue
        j=[u()]+vec(2)
        A=[vec(5)for _ in range(3)]
        Q=[[0,*vec(3),0,*vec(2)]for _ in range(3)]
        q=[x%13 for x in dot(Q,[y[i]*y[k]for i,k in qshape])]
        if not any(q):continue
        if total%3==0:
            r=u()
            for v,f,k in zip(j,A,q,strict=True):
                f[0]=((v+r*r*k)*pow(2*r,-1,13)-sum(a*b for a,b in zip(f[1:],y[1:])))*pow(y[0],-1,13)%13
        eta=[x%13 for x in dot(A,y)]
        Z=[nmod_poly([v,-2*f,k],13)for v,f,k in zip(j,eta,q,strict=True)]
        good=Z[0].gcd(Z[1]).gcd(Z[2]).degree()>0
        for full in (True,False):
            M,R,C=augment(*build(j,D,A,Q,full),full,y[0],y[1])
            assert (rank(M)<len(C))==(good if full else rank([j,eta,q])<3)
        pos+=good;total+=1
    print(total,'instances,',pos,'with a common root')

def support():
    T=nmod_mpoly_ctx.get(('z','a','b','u'),13)
    z,a,b,u=T.gens()
    I=z**0;O=0*z
    def sq(f):return prod(f,f,2*(len(f)-1))
    def finite(M):
        N=[sum((M[j]*comb(6-j,i-j)*(-z)**(i-j)/2**i for j in range(i+1)),O)for i in range(7)]
        return prod([I]+[O]*12+[-z**13],N,32)
    def check(P,kind):
        P=P+[O]*(33-len(P))
        H=root(P,16);C=root(H,8);V=prod(C,prod(C,C,7),7)
        def f(n,i):return (n-2*i-6)*V[n-i]
        def B(n,i):return f(n,i)-f(n,5)*f(5,i)/2
        det=B(6,3)*B(7,4)-B(7,3)*B(6,4)
        F,L,J,E,q=forms(P)
        assert not any(L)and not any(q)
        assert all(not v for i,v in F.items()if i!=9)
        eta=[I,P[1],P[3]-P[1]*P[2]/8]
        minors=[J[i]*eta[j]-J[j]*eta[i]for i,j in [(0,1),(0,2),(1,2)]]
        if kind=='double':
            assert not F[9]and det and any(minors)
            return
        assert det.gcd(F[9])==1
        h=F[9]
        for x in minors:h=h.gcd(x)
        assert h=={'square':a**2-4*b,'U':z-a,'infU':a}.get(kind,I)
    Y=[I,-z];D=[I,a,b]
    check(prod([comb(16,i)*(-z)**i for i in range(17)],sq(D),20),'square')
    check(finite(sq(prod(Y,D,3))),'D')
    check(finite(sq(prod(sq(Y),[I,a],3))),'double')
    check(finite(prod(sq(prod(Y,[I,a],2)),[I,O,b],6)),'U')
    check(sq([I,a,b,u]),'infD')
    check(prod(sq(D),[I,O,u],6),'infU')
    print('Boundary leading minors OK')

if __name__=='__main__':
    for h in [False,True]:
        T,F,M,rw,cw=anchored(h)
        print(len(M),len(cw),max(rw),sum(len(f)for row in M for f in row))
    support()
    abstract()
