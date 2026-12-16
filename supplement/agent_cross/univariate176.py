"""Independent univariate check of unit176.cert in characteristic 13.
No project imports, no shifted search, no multiplication matrices.
"""
from flint import nmod_mpoly_ctx,ctx
from math import comb
from itertools import permutations
from pathlib import Path
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
U=nmod_mpoly_ctx.get(('t','z','a','b','d','g'),13)
t,z,a,b,d,g=U.gens()
Z=0*t;I=Z+1
def mul(A,B,k):
    s=[Z]*(k+1)
    for i,u in enumerate(A):
        if i>k:break
        for j,v in enumerate(B[:k-i+1]):s[i+j]+=u*v
    return s
def power(A,m,k):
    s=[I]
    for i in range(m):s=mul(s,A,k)
    return s
def det(rows):
    total=Z
    for p in permutations(range(4)):
        y=I*(-1)**sum(i>j for l,i in enumerate(p)for j in p[l+1:])
        for i in range(4):y*=rows[i][p[i]]
        total+=y
    return total
def forms(level):
    # X_9/2 = t*g+r. Construct the normalized chart independently.
    c=t-(5*z*a*a+11*z*b+10*a**3+3*a*b)/2
    rev=[I,a,b,c,d,Z]
    Y=[comb(16,i)*(-z)**i for i in range(17)]
    H5=power(mul(Y,rev,5),7,5)
    e=level-(2*H5[5]+z*H5[4]+2*z**2*a**3+5*z**2*a*b+3*z**2*c+9*z**3*a**2+3*z**3*b+10*z**4*a+3*z**5)
    rev[-1]=e
    P=mul(Y,rev,32)
    P[6]+=g
    P[19]-=2*g*z**13
    H=power(P,7,16)
    for i in range(13,17):H[i]-=P[1]**13*H[i-13]/2
    assert 2*H[5]+z*H[4]+2*z**2*a**3+5*z**2*a*b+3*z**2*c+9*z**3*a**2+3*z**3*b+10*z**4*a+3*z**5==level
    C=power(P,10,8)
    err=mul(H,H,32)
    G=[x-y for x,y in zip(err,P)]
    J=[x-y for x,y in zip(mul(C,C,11),H)]
    assert not any(G[:17]+J[:9])
    L=mul(G[20:24],power(C,12,3),3)
    E=[x-y for x,y in zip(G[20:28],mul(C,L,7))]
    assert not any(E[:4])
    phi=J[10]*(E[7]-C[3]*E[4])-J[11]*(E[6]-C[2]*E[4])
    assert J[9].derivative(5)==2*t
    r=J[9].subs({'g':0})/2
    W=P[:9]
    V=power(W,5,20)
    ZZ=[I,-2*z,z*z]
    C3=power(C,3,6)
    K=mul([Z]+[x/(i+1)for i,x in enumerate(C3)],mul(ZZ,V,7),7)
    delta=K[4]
    T=[2*(3-i)*u for i,u in enumerate(H)]
    sv=[Z]*8
    for n in range(4,8):
        sv[n]=sum((j-n-1)*T[j]*z**(11+n-j) for j in range(n+2,16))*(-1)
    sv[3]=-mul(K,sv,7)[7]
    for n in range(4,8):sv[n]*=delta
    Zs=mul(ZZ,sv,7)
    F=[delta*z**11*T[j]+Zs[j] for j in range(8)]
    assert not F[6] and not F[7]
    VFs=mul(V,F,20)
    D22=sum((3*i-44)*W[i]*H[22-i] for i in range(6,9))
    A23=g*F[3]-delta*(D22//(z*z))
    assert not D22%(z*z)
    # Use the augmented minor directly in the variables ell_3,ell_4,ell_5.
    gamma=g*z**13
    rows=[[-gamma*mul(T[:6],V,7)[7],V[4],V[3],V[2]]]
    for k in range(2):
        R=g*z**3*sum(comb(15-i,k)*T[i]*z**(15-i)for i in range(6,16))
        rows.append([R]+[comb(15-i,k)*z**(5-i)for i in (3,4,5)])
    rows.append([-2*z**3*e*H[16]+4*gamma*H[5],Z,Z,I])
    minor=11*det(rows)
    assert not minor%(z**4)
    return r,G[18],[G[17],G[19],L[1]-C[1]*L[0]/2,E[5]-C[1]*E[4],L[0],
                     VFs[7],VFs[20],A23,minor//(z**4),phi]

def clear_g(p,r,m):
    # t^m p(g=-r/t), with no rational coefficients.
    parts=[{} for _ in range(m+1)]
    for exp,v in p.to_dict().items():
        assert exp[-1]<=m
        parts[exp[-1]][exp[:-1]+(0,)]=int(v)
    return sum((U.from_dict(P)*t**(m-i)*(-r)**i for i,P in enumerate(parts)if P),Z)
def check(level):
    r,F18,Fs=forms(level)
    P9=clear_g(F18,r,3)
    assert P9.degrees()[0]==9 and P9.coeffs()[0]==4
    rho=r.subs({'t':0})
    tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
    co=[{}for _ in range(90)]
    mult=[0]*10
    with Path(__file__).with_name('unit176.cert' if level else 'edge176.cert').open()as f:
        for line in f:
            k,n,j,A,B,D,H,v=map(int,line.split())
            assert k==0 and n==(61 if level else 48) and 0<=j<90 and min(A,B,D,H)>=0 and 0<v<13
            assert level or H==0
            w=(17,19,21,25,20,21,34,23,25,37)[j//9]+(0,3,6,9,12,15,18,6,12)[j%9]
            C=n-w-A-2*B-4*D-5*H
            assert C>=0
            key=0,C,A,B,D,0
            co[j][key]=(co[j].get(key,0)+v)%13
            mult[j//9]+=1
    print('Block counts',mult,flush=True)
    assert sum(mult)==(129492 if level else 12928)
    total=Z
    # At t=0, X9 forces rho=0, u=g+r'(0). Use a fresh ring ordered by g.
    G=nmod_mpoly_ctx.get(('g','z','a','b','d'),13)
    gg,zz,aa,bb,dd=G.gens()
    def at0(p):return p.compose(gg*0,zz,aa,bb,dd,gg)
    u0=gg+at0(r.derivative(0))
    total0=0*gg
    for i,x in enumerate(Fs):
        L=sum((U.from_dict(co[9*i+j])*tb[j] for j in range(9)),Z)
        F=clear_g(x,r,6)
        total+=L*F
        L0=sum((at0(U.from_dict(co[9*i+j]))*s for j,s in [(0,1),(7,u0),(8,u0**2)]),gg*0)
        total0+=L0*at0(x)
        print('block',i+1,'g-degree',x.degrees()[-1],'total terms',len(total),flush=True)
    goal=z**6*t**8 if level else -z**42*r*t**7
    assert not (total-goal)%P9
    R0=at0(F18)
    assert R0.degrees()[0]==3 and R0.coeffs()[0]==8
    goal0=zz**6 if level else zz**42*gg
    assert not ((total0-goal0)%R0)%at0(rho)
    print('Both t charts checked for Lambda =',level)
if __name__=='__main__':
    check(0)
    check(1)
