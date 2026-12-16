"""Two low-end rows for score 176 and two genuine cubic-or-lower gate equations."""
import sys,subprocess
from audit_d3 import moments,conv,prod,degree,here,write13,wt
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')

def recover():
    (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,M,K)=moments(2)
    z,a,b,c,d,e,g=T.gens()
    theta=F[9].derivative('g')
    W=P[:9]
    W5=[z**0]
    for _ in range(5):W5=prod(W5,W,10)
    h0=3*(3*e-z*d)*h[15]-6*z*e*h[14]
    h1=(3*e-z*d)*h[16]-4*z*e*h[15]
    h2=-2*e*h[16]
    for n,v in enumerate([z**2*h0,z**2*h1,z**3*h2],22):
        assert v==sum((i-2*(n-i))*W[i]*h[n-i]for i in range(n-16,9))
    V0=[0*z]*3+[h0,h1,z*h2]+[0*z]*5
    for i in range(4,11):V0[i]+=2*(i-3)*g*z**11*h[i]
    V1=[0*z,6*z**0,W[1]]+[0*z]*8
    cb=C[1]/2
    m=W[3]-cb*W[2]
    def jet(U):
        Y=prod(W,[0*z if i==7 else conv(W5,U,i)/(7-i) for i in range(11)],10)
        q=[]
        for i in range(7):q.append(Y[i]-conv(C,q,i))
        # Keep the would-be sixth coefficient as an equation, never subtract it here.
        res=[Y[i]-conv(C,q[:6],i)for i in range(11)]
        return q,res[8]-W[1]*res[7],res[10]-cb*res[9]-m*res[7],conv(W5,U,7)
    U,C0,D0,K7=jet(V0)
    V,C1,D1,D7=jet(V1)
    assert not any(U[:3]) and V[:3]==[0,1,cb]
    A,B=U[3:5]
    p=(C[2]-cb**2)/2
    b0=C[3]/2-cb*p
    rho=C[5]-cb*C[4]
    K6,D6=U[6],V[6]
    assert A==h0/4 and V[3]==p and V[4]==b0-2*theta
    tau=(z*z+2*z*a+a*a+6*b)/10
    N=p*(2*V[4]-cb*p)-2*cb**2*V[4]-rho
    assert N==2*D6+4*theta*tau
    assert D6.derivative('e')==8 and not D6.derivative('g') and D7.derivative('g')==4
    for f,n in zip([A,B,C0,C1,D0,D1,K6,D6,K7,D7,N,tau],[20,21,25,7,27,9,23,5,24,6,5,2]):
        assert degree(f)==n
    print('Low coefficients, slope identities, and the r^2 cancellation OK.')
    return list(F.values())+[D6,D7]

def gate():
    T=nmod_mpoly_ctx.get(('A','B','p','b','c','theta','U','m','tau','d6','k6',
                           'c0','c1','d0','d1','j1','j2','j3','M','r','t','s'),13)
    A,B,p,b,c,theta,u,m,tau,d6,k6,c0,c1,d0,d1,j1,j2,j3,M,r,t,s=T.gens()
    k=b-2*theta
    N=2*d6+4*theta*tau
    rho=p*(2*k-c*p)-2*c*c*k-N
    q0=A*(2*B-c*A)
    h=B+(c-u)*A
    q1=2*A*k+2*p*B-2*c*p*A-2*c*c*B-2*m*A
    L=[r,c*r,A+p*r,B+k*r]
    LC=prod(L,L,5)
    proj=[LC[2]-r*r*(2*p+c*c),LC[3]-r*r*(2*b+2*c*p),LC[5]-c*LC[4]-r*r*rho]
    assert proj[0]==2*r*A
    assert proj[1]-u*proj[0]==2*r*(h-2*theta*r)
    assert proj[2]-m*proj[0]==q0+q1*r+N*r*r
    f1=2*j1*t*t-2*M*t+r*A
    f2=4*j2*t*t-4*t*(c0+c1*r)+proj[1]-u*proj[0]
    f3=4*j3*t*t-4*t*(d0+d1*r)+proj[2]-m*proj[0]
    J=j3+tau*j2
    C=d0+tau*c0
    D=d1+tau*c1
    K=q1+2*tau*h-2*k6
    reduced=4*J*t*t-4*C*t+q0+(K-4*D*t)*r
    assert f3+tau*f2-2*r*(d6*r+k6)==reduced
    X=j2-2*c1*s-4*theta*s*s
    y=c0-s*h
    def subr(f):return f.compose(*[2*s*t if x==r else x for x in T.gens()])
    assert subr(f1)==2*t*(j1*t-M+s*A)
    assert subr(f2)==4*t*(X*t-y)
    assert subr(reduced)==4*(J-2*D*s)*t*t+(2*s*K-4*C)*t+q0
    P=X*(M-s*A)-j1*y
    Q=4*(J-2*D*s)*(M-s*A)**2+(2*s*K-4*C)*j1*(M-s*A)+j1*j1*q0
    assert P.degrees()[-1]==3 and Q.degrees()[-1]==3
    assert (P-4*theta*A*s**3).degrees()[-1]<=2
    assert (theta*Q+2*D*A*P).degrees()[-1]<=2
    assert (2*s*(M-s*A)*d6+j1*k6).degrees()[-1]==2
    print('Three projected rows, cubic and quadratic-elimination identities OK.')

def verify():
    p=here/'four_67.txt'
    prev=p.read_bytes()if p.is_file()else None
    write13(p,recover(),wt)
    if prev is not None:assert prev==p.read_bytes()
    variants=[]
    if '--rerun' in sys.argv:variants.append('down13')
    if '--cross' in sys.argv:variants.append('downcross13')
    for exe in variants or [None]:
        if exe:
            out=subprocess.check_output([str(here.parent/'tmp'/(exe+'.exe')),str(p),'6','36','1','123456','7','eg:0605600'],text=True)
        else:out=(here/'four_67_down13360605600.log').read_text(encoding='utf-8-sig')
        assert 'pass 0 new 1348 terms 871813 first 6' in out
        assert out.splitlines()[-1]=='zero monomial exponents z,e,g 0 1 1'
        print(exe or 'saved input','D6=D7=0 gives e*g=0.')

if __name__=='__main__':
    gate()
    verify()
