"""Closed chart for the score-176 quadratic quotient in characteristic 13."""
from audit_d3 import moments,conv,prod,degree,here,write13,wt
from flint import nmod_mpoly_ctx
import sys,subprocess
if not __debug__:raise RuntimeError('enable assertions')
(T,rows,h,C,W5,cols,F,L,j,eta,q,P),(I,M,K)=moments(2)
z,a,b,c,d,e,g=T.gens()
one=z**0
nil=0*z
delta=K[4]
W=P[:9]
Z=[one,-2*z,z*z]
V=[one]
for _ in range(5):V=prod(V,W,len(V)+7)
u=[nil]*4+[-sum((2*(3-i)*h[i]*(i-n-1)*z**(11+n-i) for i in range(n+2,16)),nil)for n in range(4,11)]
s=[delta*w for w in u]
s[3]=-conv(K,u,7)
psi=conv(M,s,7)
fn=[delta*z**11*2*(3-i)*h[i]+conv(Z,s,i)for i in range(6)]
chi=conv(V,fn,20)
cut=2*h[5]+z*h[4]+2*z*z*a**3+5*z*z*a*b+3*z*z*c+9*z**3*a*a+3*z**3*b+10*z**4*a+3*z**5
first=list(F.values())+[L[0]]
nine=first+[psi,chi]
def sq(x):return x.compose(one,2*a,a*a+2*b,2*a*b,b*b,nil,nil)
def second(x):return x.compose(one,2*a-1,a*a-2*a,-a*a,nil,nil,nil)
def nonsquare(x):return x.compose(nil,2*a,a*a+2*b-1,2*a*(b-1),b*b-a*a-2*b,-2*a*b,-b*b)

def identities():
    assert cut.derivative(5)==1 and not cut.derivative(6) and degree(cut)==5
    assert conv(K,s,7)==0 and conv(V,fn,7)==psi
    assert [degree(x)for x in (delta,psi,chi)]==[3,21,34]
    assert not any(delta*z**11*2*(3-i)*h[i]+conv(Z,s,i)for i in range(6,11))
    # Check the missing coefficients using the polynomial Euler derivative.
    W6=prod(V,W,39)
    HH=prod(h,W6,39)
    N=[sum(((i-2*(n-i))*W[i]*h[n-i]for i in range(max(0,n-16),min(n+1,9))),nil)for n in range(25)]
    for n in range(40):assert n*HH[n]==-conv(V,N,n)/2
    print('Euler identity through 39; extra weights 21,34; cut weight 5.')

def boundaries():
    assert sq(cut)==second(cut)==0
    false_example=(1,4,6,4,1,0,0)
    assert not any(int(f(*false_example))for f in nine)
    assert int(h[5](*false_example))==2
    # The sole potential high-order overlap with Q(1)=0 from FINITE27_OVERLAP.
    assert int(L[0](1,1,6,3,8,7,7))==10
    assert cut.subs({'z':0})==2*h[5].subs({'z':0})
    assert nonsquare(cut)==3*a
    ff,pp,qq=map(nonsquare,(F[9],psi,chi))
    assert not ff%a and not pp%a and not qq%(a*a)
    ff,pp,qq=ff//a,pp//a,qq//(a*a)
    r=ff.resultant(pp,2)
    s=ff.resultant(qq,2)
    assert r.degrees()[1]==24 and s.degrees()[1]==58 and r.gcd(s)==1
    print('Both finite families vanish on the cut; nonsquare resultant degrees 24 and 58, gcd 1.')

def unit(mode=None):
    edge=[d,e-z**5]+[f.subs({'d':0,'e':0}) for f in first]
    e0=[e-cut.subs({'e':0})]+[f.subs({'e':0}) for f in first]
    jobs=[('k2cut',first+[cut],39,'0605600','pass 0 new 1477 terms 1700222 first 6','variable 6 unit at weight 6'),
          ('k2edge',edge,34,'0605600','pass 0 new 478 terms 187970 first 7','variable 6 unit at weight 12'),
          ('k2e0',e0,37,'0505600','pass 2 new 1373 terms 1700785 first 7','zero monomial exponents z,e,g 0 0 2')]
    for name,polys,bound,order,progress,answer in jobs:
        p=here/(name+'.txt')
        old=p.read_bytes() if p.exists() else None
        write13(p,polys,wt)
        if old is not None:assert p.read_bytes()==old
        for tag in ('down13','downcross13'):
            if tag=='downcross13' and name=='k2e0':continue
            target=here/(name+'_'+tag+str(bound)+order+'.log')
            if mode==tag:
                out=subprocess.check_output([str(here.parent/'tmp'/(tag+'.exe')),str(p),'6',str(bound),'1','123456','7','eg:'+order],text=True,timeout=30)
                target.write_text(out,encoding='utf8')
            out=target.read_text(encoding='utf-8-sig')
            assert progress in out
            assert out.splitlines()[-1]==answer
    print('Ordinary cut and finite-edge eliminations verified.')

def normalized(level=1):
    assert level in (0,1)
    ee=level+e-cut
    assert not ee.derivative(5)
    vv=(z,a,b,c,d,ee,g)
    assert cut.compose(*vv)==level
    out=[p.compose(*vv)for p in nine]
    for p,w0 in zip(out,(9,17,18,19,21,25,20,21,34)):
        assert not p.degrees()[5]
        assert all(0<=sum(x*y for x,y in zip(m,wt))<=w0 and (w0-sum(x*y for x,y in zip(m,wt)))%5==0 for m in p.monoms())
    return ee,out

if __name__=='__main__':
    unit('downcross13' if '--cross' in sys.argv else 'down13' if '--rerun' in sys.argv else None)
    identities()
    boundaries()
    ee,out=normalized()
    print('Normalized row sizes:',[len(p)for p in out])
