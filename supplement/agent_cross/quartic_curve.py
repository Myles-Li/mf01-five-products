"""Score 176. A proper plane curve and finite fibers, without L4=0."""
import subprocess,sys
from pathlib import Path
from flint import nmod_mpoly_ctx,nmod_poly
from math import comb
from audit_d3 import moments,conv,prod,degree,here,write13,wt,inspect
if not __debug__:raise RuntimeError('enable assertions')

def verify_units(F,theta,Z,run=False):
    for i,x in enumerate([theta,Z+3*theta]):
        name='quartic_unit'+str(i)
        path=here/(name+'.txt')
        data=path.read_bytes() if path.exists() else None
        write13(path,list(F.values())+[x],wt)
        if data is not None:assert data==path.read_bytes()
        if run:
            out=subprocess.check_output([str(here.parent/'tmp'/'down13.exe'),str(path),
                                        '6','44','1','123456','7','eg:0605600'],text=True)
        else:out=(here/(name+'.log')).read_text(encoding='utf-8-sig')
        if i==0:assert out.splitlines()[-1]=='zero monomial exponents z,e,g 0 1 1'
        if i==1:
            assert 'point at weight 6 1 10 12 9 7 8' in out.splitlines()
            L,j,t,q,_=inspect(2,[1,10,12,9,7,8])
            assert sum(j[i]*(t[(i+1)%3]*q[(i+2)%3]-q[(i+1)%3]*t[(i+2)%3])for i in range(3))%13==10
    print('Theta and Z+3 Theta checked, using only the six high rows, then the terminal determinant.')

def all_rows():
    (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,M,K)=moments(2)
    z,a,b,c,d,u,g=T.gens()
    theta=F[9].derivative('g')
    r=F[9].derivative('e')
    p=F[9]-theta*g-r*u
    assert theta==5*z*a**2+11*z*b+10*a**3+3*a*b+2*c
    assert r.derivative('d')==2
    assert all(t[5]==t[6]==0 for f in (r,p)for t in f.monoms())
    assert T.from_dict({t:int(v)for t,v in F[25].to_dict().items()if t[5]+t[6]>=5})==12*u**5
    Z=z**3+8*a*z**2
    verify_units(F,theta,Z,'--rerun' in sys.argv)
    def poly(f,k,n):
        co=[T.from_dict({t[:6]+(0,):int(v)for t,v in f.to_dict().items()if t[6]==i})for i in range(k+1)]
        assert f==sum(v*g**i for i,v in enumerate(co))
        assert all(t[5]+t[6]<=n for t in f.monoms())
        v=sum(w*theta**(k-i)*(-r*u-p)**i for i,w in enumerate(co))
        return v.compose(z,a,b,c,d,u+(2*z+9*a)*d,g)
    A=poly(F[17],2,3)
    B=poly(F[19]-(10*(z+4*a)/6)*F[18],3,3)
    H=poly(F[18],3,3)
    X=poly(F[21],3,4)
    assert list(map(degree,[A,B,H,X]))==[23,28,27,30]
    def top(f,n,m):
        w=lambda t:2*t[4]+t[5]
        assert max(w(t)for t in f.monoms())==n
        assert max(t[5]for t in f.monoms())<=m
        v=T.from_dict({t:int(c)for t,c in f.to_dict().items()if w(t)==n})
        return v.compose(z,a,b,c,z**0,-g*theta/2,g)
    assert top(A,7,3)==theta**2*g*(theta*g**2+6*theta+6*Z)
    assert top(B,8,3)==theta**3*(-theta+(3*g**2+4)*Z)
    assert top(H,9,3)==theta**3*g*(6+8*g**2)
    assert top(X,9,4)==theta**3*g*((3*g**2+8)*theta+2*Z)
    assert (6+8*9)%13==0 and (9+6+6*4)%13==0 and (-1+(3*9+4)*4)%13==6
    print('Four weighted initial forms OK; F25 contributes 12 e^5.')
    return T,theta,A,B,H,X

def det(M):
    # Fraction-free elimination in a polynomial ring. Every division checked.
    n=len(M)
    M=[row[:]for row in M]
    one=M[0][0]**0
    sign=1
    prev=one
    for k in range(n-1):
        p=next((i for i in range(k,n) if M[i][k]),None)
        if p is None:return 0*one
        if p!=k:M[k],M[p]=M[p],M[k];sign=-sign
        pivot=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=M[i][j]*pivot-M[k][j]*M[i][k]
                if not x:M[i][j]=0*one
                else:
                    q=x//prev
                    assert q*prev==x
                    M[i][j]=q
        prev=pivot
    return sign*M[-1][-1]

def syl(A,B):
    m,n=len(A)-1,len(B)-1
    zero=0*A[0]
    return det([[zero]*i+A+[zero]*(n-i-1)for i in range(n)]+[[zero]*i+B+[zero]*(m-i-1)for i in range(m)])

def coeff(f,x,n):
    j=f.context().names().index(x)
    assert f.degrees()[j]<=n
    return [f.context().from_dict({t[:j]+(0,)+t[j+1:]:int(v)for t,v in f.to_dict().items()if t[j]==i})
            for i in reversed(range(n+1))]

def univariate(P,n):
    assert P.degrees()[1]==n
    A=[nmod_poly([],13)for i in range(n+1)]
    for t,v in P.to_dict().items():
        assert not any(t[2:])
        A[n-t[1]][t[0]]=int(v)
    return A

def direct_rows(a,b):
    # Independent expansion of P after z=1 and a,b specialization.
    W=nmod_mpoly_ctx.get(('c','d','u','g'),13)
    c,d,u,g=W.gens()
    e=u+(2+9*a)*d
    Q=[1+0*c,a+0*c,b+0*c,c,d,e]
    P=prod(Q,[(-1)**j*comb(16,j) for j in range(17)],21)
    P[6]+=g
    P[19]-=2*g
    def root(T,m):
        D=[1+0*c]
        for n in range(1,m+1):D.append(7*(T[n]-sum(D[i]*D[n-i]for i in range(1,n))))
        return D
    H=root(P,16)
    C=root(H,8)
    J=conv(C,C,9)-H[9]
    theta=J.derivative('g')
    v=J-g*theta
    G={n:conv(H,H,n)-P[n]for n in range(17,22)}
    def project(U,k):
        return sum(b*theta**(k-i)*(-v)**i for i,b in enumerate(coeff(U,'g',k)[::-1]))
    return W,theta,project(G[17],2),project(G[19]-10*(1+4*a)*G[18]/6,3),project(G[18],3),project(G[21]-3*C[1]*G[20]/2,3)

def check_polys(Z,at,mode):
    W,t,A,B,H,X=Z
    def elim(f,g,m,n,r):
        raw=syl(coeff(f,'u',m),coeff(g,'u',n))
        if f.degrees()[2]==m and g.degrees()[2]==n:assert raw==f.resultant(g,'u')
        assert not raw%(t**r)
        return raw//(t**r)
    P=elim(A,B,3,3,6)
    Q=elim(A,H,3,3,6)
    if mode=='monic':
        assert t==2
        # Leading c coefficient: Q has d-degree 18 at this specialization.
        p=univariate(P,18)
        q=[nmod_poly([],13)]+univariate(Q,18)
        assert syl(p,q)==1
        print('The c^636 coefficient is 1.')
        return
    R=elim(H,X,3,4,9)
    p,q,r=univariate(P,18),univariate(Q,19),univariate(R,25)
    D=syl(p,q)
    S=syl(q,r)
    assert (D.degree(),S.degree())==(636,791) and D[636]==1
    for h,k,l in [(P,Q,D),(Q,R,S)]:
        val=h.resultant(k,'d')
        assert val==sum(int(v)*W.gens()[0]**i for i,v in enumerate(l.coeffs()))
    gcd,U,V=D.xgcd(S)
    assert gcd==1 and U*D+V*S==1
    print('At',at,'D,S degrees',D.degree(),S.degree(),'gcd',gcd,'Bezout degrees',U.degree(),V.degree())
    data=''.join(name+' '+' '.join(str(int(v)) for v in x.coeffs())+'\n'for name,x in [('D',D),('S',S),('U',U),('V',V)])
    dest=here/'quartic_bezout.txt'
    if dest.exists():assert dest.read_text(encoding='ascii')==data
    else:dest.write_text(data,encoding='ascii')

def check():
    T,t,A,B,H,X=all_rows()
    W=nmod_mpoly_ctx.get(('c','d','u','g'),13)
    c,d,u,g=W.gens()
    for at,mode in [((0,0,0,1),'monic'),((1,4,3,None),'curve')]:
        z,a,b,cc=at
        subs=[z+0*c,a+0*c,b+0*c,c if cc is None else cc+0*c,d,u,g]
        rows=(W,)+tuple(f.compose(*subs)for f in [t,A,B,H,X])
        if mode=='curve':
            assert rows==direct_rows(a,b)
            assert rows[1]==2*c+9
        check_polys(rows,at,mode)
    assert 4*27+3*30-12*5-9*3==111
    assert 19*90+18*87-18*19*4==1908
    assert 25*87+19*111-25*19*4==2384
    assert 636*2384==1516224
    print('Curve and finite-fiber checks OK.')

if __name__=='__main__':check()
