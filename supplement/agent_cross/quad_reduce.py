"""Score 176, quadratic quotient. Seven inputs, three denominators and two resultants."""
from audit_d3 import moments,conv,prod,degree,here,write13,wt
from quad_boundary import syl
from flint import nmod_poly,nmod_mat
import subprocess,sys
if not __debug__:raise RuntimeError('enable assertions')

def chart():
    (T,R,h,C,W5,cols,F,L,J,E,q,P),(I,M,K)=moments(2)
    z,a,b,c,d,e,g=T.gens()
    theta=F[9].derivative('g')
    r=F[9].derivative('e')
    p=F[9]-theta*g-r*e
    assert theta==5*z*a**2+11*z*b+10*a**3+3*a*b+2*c
    assert not any(v.derivative(x) for v in (theta,r,p) for x in ('e','g'))
    assert r.derivative('d')==2
    Z=z**3+8*a*z**2
    extra=[theta,Z+3*theta,5*Z**2+Z*theta+theta**2]
    assert T.from_dict({t:int(v)for t,v in L[0].to_dict().items()if t[5]+t[6]>=4})==8*e**4
    return T,F,L,J,E,q,P,theta,r,p,Z,extra

def checks(F,L,extra,rerun=False):
    plans=[('theta2',37,'zero monomial exponents z,e,g 0 1 1'),
           ('rescond0',37,'variable 6 unit at weight 6'),
           ('rescond1',38,'unit at weight 37')]
    for f,(name,d,want) in zip(extra,plans):
        path=here/(name+'.txt')
        data=path.read_bytes() if path.exists() else None
        write13(path,list(F.values())+[L[0],f],wt)
        if data is not None:assert data==path.read_bytes()
        if rerun:
            out=subprocess.check_output([str(here.parent/'tmp'/'down13.exe'),str(path),
                                         '6',str(d),'1','123456','7','eg:0605600'],text=True)
        else:out=(here/(name+'.log')).read_text(encoding='utf-8-sig')
        assert out.splitlines()[-1]==want
        print(name,'OK:',want,flush=True)

def reduced():
    T,F,L,J,E,q,P,theta,r,p,Z,extra=chart()
    z,a,b,c,d,e,g=T.gens()
    u=e
    checks(F,L,extra,'--rerun' in sys.argv)
    def poly(f,k):
        co=[T.from_dict({t[:6]+(0,):int(v)for t,v in f.to_dict().items()if t[6]==i})for i in range(k+1)]
        assert f==sum(v*g**i for i,v in enumerate(co))
        assert all(t[5]+t[6]<=3 for t in f.monoms())
        val=sum(v*theta**(k-i)*(-r*e-p)**i for i,v in enumerate(co))
        return val.compose(z,a,b,c,d,u+(2*z+9*a)*d,g)
    A=poly(F[17],2)
    B=poly(F[19]-(10*(z+4*a)/6)*F[18],3)
    H=poly(F[18],3)
    assert [degree(x)for x in (A,B,H)]==[23,28,27]
    # Leading parts for (d,u) weights (2,1).
    def top(f,dd):
        w=lambda t:2*t[4]+t[5]
        assert max(w(t)for t in f.monoms())==dd
        assert max(t[5]for t in f.monoms())<=3
        v=T.from_dict({t:int(c)for t,c in f.to_dict().items()if w(t)==dd})
        return v.compose(z,a,b,c,z**0,-g*theta/2,g)
    assert top(A,7)==theta**2*g*(theta*g**2+6*theta+6*Z)
    assert top(B,8)==theta**3*(-theta+(3*g**2+4)*Z)
    assert top(H,9)==theta**3*g*(6+8*g**2)
    assert -theta**2+(-18*theta-18*Z+4*theta)*Z==-extra[2]
    print('Weighted leading parts (7,8,9) and exceptional factors OK.')
    return T,A,B,H

def small_resultants():
    T,A,B,H=reduced()
    z,a,b,c,d,e,g=T.gens()
    def specialized(f):
        v=f.compose(0*z,0*z,0*z,z**0,d,e,g)
        out=[nmod_poly([],13)for i in range(4)]
        for t,x in v.to_dict().items():
            assert not any(t[:4]) and t[6]==0
            out[3-t[5]][t[4]]=int(x)
        return out
    A0,B0,H0=map(specialized,(A,B,H))
    P=syl(A0,B0)
    Q=syl(A0,H0)
    X=nmod_poly([0,1],13)
    assert P==5*X**18+X**15+5*X**9+6*X**3
    assert Q==4*X**18+2*X**15+4*X**12+8*X**9+11*X**6+11*X**3+1
    assert P.gcd(Q)==1
    # At this point theta=2; theta^6=-1. Retain the nominal degree 19 for Q.
    fc=[int((-P)[i])for i in reversed(range(19))]
    gc=[int((-Q)[i])for i in reversed(range(20))]
    mat=[[0]*i+fc+[0]*(18-i)for i in range(19)]
    mat+=[[0]*i+gc+[0]*(17-i)for i in range(18)]
    val=nmod_mat(mat,13).det()
    assert int(val)==1
    assert 3*23+3*28-9*5-6*3==90 and 3*23+3*27-9*5-6*3==87
    assert 19*90+18*87-18*19*4==3*636
    print('Two degree-18 specializations:',P,Q)
    print('Normalized padded determinant =',val,'and c-degree = 636.')

if __name__=='__main__':small_resultants()
