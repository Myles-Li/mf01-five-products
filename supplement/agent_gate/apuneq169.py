"""Three jet orders for the finite unequal-AP case, (13,13)."""
from pathlib import Path
import sys,ctypes,os
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('enable assertions')
from flint import nmod_mpoly_ctx,nmod_mat,nmod_poly,ctx
ctx.threads=1
from math import comb
R=nmod_mpoly_ctx.get(('X','l'),13)
X,l=R.gens()
I=X**0;O=0*I
P=l**4+l**3+l*l+l+1
Y=X**2-1
S=Y**8;B=Y**4
def red(f):return f%P
def co(f,i):
    return red(sum((int(c)*l**j for (k,j),c in f.to_dict().items()if k==i),O))
def eq(x,y):return not red(x-y)
def root(U):
    z=[I]
    for i in range(1,len(U)):z.append(red((U[i]-sum((z[j]*z[i-j]for j in range(1,i)),O))/2))
    return z
def one(A,beta):
    W=[I,O,I]+[O]*12
    H=root(W);D=root(H)
    W1=[O]*15
    W1[3]=9-3*A;W1[5]=4*A;W1[13]=-beta
    def deriv(H,V):
        z=[O]
        for i in range(1,15):z.append(red(V[i]/2-sum((H[j]*z[i-j]for j in range(1,i)),O)))
        return z
    H1=deriv(H,W1);D1=deriv(D,H1)
    assert eq(H1[9],-1) and eq(H1[11],9-2*A)and eq(D1[5],4+4*A)
    return H,H1,D,D1
def layer(U1,U2,d):
    ret=[]
    for i in range(d+1):
        for j in range(d+1-i):
            p=i%2;q=j%2
            if i+j+p+q==d and U1[p][i] and U2[q][j]:
                scalar=red(U1[p][i]*U2[q][j]*l**(j+q))
                den=(X-1)**i*(-X-1)**j
                ret.append((scalar,den))
    return ret
def floor(head,L):
    return red(sum((c*(head//h)for c,h in L),O))
def neg(head,L,Q):
    return red(sum((c*((head*Q)//h-(head//h)*Q)for c,h in L),O))
def three(G):
    return [co(G,15),co(G,14),co(G,13)]
def verify(bp,bm):
    a,d=9+5*l,9+5*l**4
    h,hd,z,zd=one(a,bp)
    k,kd,w,wd=one(d,bm)
    def square(n):return layer((h,hd),(k,kd),n)
    def fourth(n):return layer((z,zd),(w,wd),n)
    A2=floor(S,square(2));A4=floor(S,square(4))
    B2=floor(B,fourth(2));B4=floor(B,fourth(4))
    J=-2*neg(B,fourth(6),B)
    assert not co(J,7)
    m0,m2,m4=map(square,(10,12,14))
    G0=-2*neg(S,m0,S)
    assert eq(G0,9*Y**6)
    U0=G0//B
    G2=-2*(neg(S,m0,A2)+neg(S,m2,S))
    adjust=[S**2//(X-s)**i % S for i,s in [(9,1),(9,-1),(10,-1)]]
    M=nmod_mat([[int(co(f,i).to_dict().get((0,0),0))for f in adjust]for i in (15,14,13)],13)
    assert int(M.det())
    H=M.inv()
    for i,x in enumerate(three(G2)):
        for j,p in enumerate(adjust):G2-=p*int(H[j,i])*x
    assert not any(three(G2))
    U2,E2=divmod(red(G2-U0*B2),B)
    assert not E2 and not co(U2,3)
    Q=red(2*(U2-co(U2,0))*(U0-co(U0,0))-co(U0,4)**2*B2-2*co(U0,4)*co(U2,4)*B)
    G4=-2*(neg(S,m0,A4)+neg(S,m2,A2)+neg(S,m4,S))
    E=red(G4-U2*B2-U0*B4)%B
    E=red(E-2*co(E,7)*(X**13%B))
    assert not co(E,7)
    return [[co(x,i) for i in (6,5,3)] for x in (J,E,Q)]
def eliminate():
    def phi(z):return -6*z**9-2*z**7+4*z**3
    def psi(z):return -3*z**11+2*z**9-6*z**7+z**5-2*z**3
    assert not red(phi(l*X)-phi(X))%X**3 and not red(psi(l*X)-l*psi(X))%X**3
    U=red(phi(l*X)-phi(X))//X**3
    V=red(psi(l*X)-l*psi(X))//X**3
    r=red(U.resultant(V,0))
    assert r==8*l**3+4*l*l+4*l+8 and r.gcd(P)==I
    a,d=9+5*l,9+5*l**4
    assert red(4*(a-l*d)+10*(1-l))==O
    assert red(-2*(a-l*l*d)+5*(1-l*l))==O
    assert P.gcd(a*d)==I
    j,e,q=verify(O,O)
    assert j==[2*l+2,10*l+3,6*l+7]
    assert q==[6*l**2+11*l+6,l**2+12,11*l**2+2]
    assert e==[12*l**3+l**2+12*l,11*l**3+6*l**2+l+12,9*l**3+4*l**2+12*l+8]
    for i,k in [(I,O),(O,I)]:
        j1,e1,q1=verify(i,k)
        assert j1==j and q1==q
        assert eq(e1[0]-e[0],i+l**4*k)
        assert all(eq(e1[h]-e[h],9*(i-l**4*k)) for h in (1,2))
    L=red(-e[2]-2*e[1])
    assert L==8*l**3+10*l**2+12*l+7
    # X now denotes beta_+, C=lambda^4 beta_-.
    C=X-L
    P0=red(X**3*d**13-l**3*C**3*a**13)
    e=[red(e[0]+X+C),red(e[1]+9*L),red(e[2]+9*L)]
    def bracket(x,y):return red(x[0]*y[1]-x[1]*y[0])
    R0=red(bracket(j,q)**2-4*bracket(j,e)*bracket(e,q))
    Z=red(R0.resultant(P0,0))
    assert Z==l**3+8*l*l+l and Z.gcd(P)==I
    print('first resultant',r)
    print('J,E,Q at beta=0',verify(O,O))
    print('final resultant',Z)
if __name__=='__main__':eliminate()
