"""Score 176. Common-root criterion with one obstruction independent of eta_1."""
from audit_d3 import moments,conv,prod,degree,here,write13,wt
from flint import nmod_mpoly_ctx,nmod_poly
from itertools import permutations
import subprocess,sys
if not __debug__:raise RuntimeError('enable assertions')

def projected_inputs():
    (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,M,K)=moments(2)
    z,a,b,c,d,e,g=T.gens()
    cb=C[1]/2
    p=(C[2]-cb*cb)/2
    b0=C[3]/2-cb*p
    u=P[1]
    m=P[3]-cb*P[2]
    tau=(z*z+2*z*a+a*a+6*b)/10
    theta=F[9].derivative('g')
    k=b0-2*theta
    assert cb-u==-cb/2
    assert 2*k-2*cb*p-2*m==-cb*(p-cb**2)
    n=J[1]-u*J[0]
    J3=J[2]-m*J[0]+tau*n
    assert (degree(n),degree(J3))==(11,13)
    return list(F.values())+[n,J3]

def check_inputs():
    p=here/'four_transverse.txt'
    prev=p.read_bytes()if p.exists()else None
    write13(p,projected_inputs(),wt)
    if prev is not None:assert prev==p.read_bytes()
    if '--rerun' in sys.argv:
        out=subprocess.check_output([str(here.parent/'tmp'/'down13.exe'),str(p),'6','39',
                                     '1','123456','7','eg:0605600'],text=True)
    else:out=(here/'four_transverse_down13390605600.log').read_text(encoding='utf-8-sig')
    assert 'pass 0 new 958 terms 2195283 first 22' in out
    assert out.splitlines()[-1]=='zero monomial exponents z,e,g 14 1 1'
    print('High six rows and two extra inputs checked, n=J=0 implies z^14*e*g=0.')

def syl(f,g):
    zero=f[0]*0
    rows=[f+[zero],[zero]+f,g+[zero],[zero]+g]
    out=zero
    for p in permutations(range(4)):
        u=(-1)**sum(i>j for n,i in enumerate(p)for j in p[n+1:])
        for n,i in enumerate(p):u*=rows[n][i]
        out+=u
    return out

def polynomial_audit():
    Z=nmod_mpoly_ctx.get(('A','H','n','J','j','C0','C1','D0','D1','K','M','r','theta','s','v'),13)
    A,H,n,J,j,C0,C1,D0,D1,K,M,r,theta,s,v=Z.gens()
    wt0=(20,21,11,13,10,25,7,27,9,23,24,18,3,4,14)
    def weight(p):return {sum(i*k for i,k in zip(t,wt0))for t in p.monoms()}
    C=C0+r*C1
    D=D0+r*D1
    U=H-2*theta*r
    W=2*A*H+K*r
    f=[n,-2*C,2*r*U]
    g=[J,-2*D,W]
    h=[j,-2*M,2*r*A]
    X=J*C-n*D
    L=n*W-2*r*J*U
    Y=2*r*U*D-C*W
    R=L*L-4*X*Y
    B=j*Y+M*L+2*r*A*X
    assert R==syl(f,g)
    assert R.degrees()[11]<=4
    assert R-(R.subs({'r':0}))==r*(R//r)
    assert R.subs({'r':0})==4*A*H*(n*n*A*H+2*C0*(J*C0-n*D0))
    assert (R-16*theta*(theta*J*J+J*C1*D1-n*D1*D1)*r**4).degrees()[11]<=3
    assert j*L**2+4*M*L*X+8*r*A*X**2==j*R+4*X*B
    assert 2*B==f[0]*(g[1]*h[2]-g[2]*h[1])-f[1]*(g[0]*h[2]-g[2]*h[0])+f[2]*(g[0]*h[1]-g[1]*h[0])
    second=r*(n*A-j*U)**2-2*(j*C-n*M)*(U*M-C*A)
    assert 4*r*second==syl(f,h)
    ell=K+4*theta*A
    last=r*(2*J*A-j*ell)**2-4*(j*D-J*M)*(ell*M-2*A*D)
    assert not (syl(g,h)-r*last)%U
    for obj,w in zip([X,L,Y,R,B,second,last],[38,52,66,104,76,80,84]):
        assert weight(obj)=={w}
    # Verify common-root reduction before dividing by j1 or a possible zero polynomial.
    gamma=n-2*C1*s-4*theta*s*s
    P=gamma*(M-s*A)-j*(C0-s*H)
    Q=4*(J-2*D1*s)*(M-s*A)**2+(2*K*s-4*D0)*j*(M-s*A)+2*A*H*j**2
    R0=2*s*(M-s*A)-j*r
    assert 2*s*P==gamma*R0+j*(r*n-2*C*s+2*U*s*s)
    assert s*s*Q==((J-2*D1*s)*(R0+2*j*r)+(K*s-2*D0)*s*j)*R0+j*j*(r*r*J-2*r*D*s+W*s*s)
    print('Cubic reduction, degree-four obstruction, three charts and their weights OK.')

def numeric_audit():
    # Exercise the complete test, including zero rows and both subbranches X=0.
    import random
    rng=random.Random(176)
    def p(x):return nmod_poly([v%13 for v in x],13)
    counts=[0,0,0];ok=[0,0,0]
    for i in range(8000):
        j,n,J,M,C,D,A,H,K,r,theta=[rng.randrange(13)for _ in range(11)]
        if not r or not theta:continue
        if i%4==1 and n:D=J*C*pow(n,-1,13)%13
        if i%4==2:n=C=0;H=2*theta*r%13
        U=(H-2*theta*r)%13
        if not(n or J) or not(A or U):continue
        W=(2*A*H+K*r)%13
        X=(J*C-n*D)%13;L=(n*W-2*r*J*U)%13;Y=(2*r*U*D-C*W)%13
        if X:
            test=(L*L-4*X*Y)%13==0 and (j*Y+M*L+2*r*A*X)%13==0
            mode=0
        elif n:
            test=L==0 and (r*(n*A-j*U)**2-2*(j*C-n*M)*(U*M-C*A))%13==0
            mode=1
        else:
            ell=K+4*theta*A
            test=L==0 and (r*(2*J*A-j*ell)**2-4*(j*D-J*M)*(ell*M-2*A*D))%13==0
            mode=2
        raw=p([2*r*U,-2*C,n]).gcd(p([W,-2*D,J])).gcd(p([2*r*A,-2*M,j]))
        assert test==(raw.degree()>0)
        counts[mode]+=1;ok[mode]+=int(test)
    assert all(ok)
    print('Independent univariate gcd checks:',counts,'passing examples:',ok)

if __name__=='__main__':
    polynomial_audit()
    numeric_audit()
    check_inputs()
