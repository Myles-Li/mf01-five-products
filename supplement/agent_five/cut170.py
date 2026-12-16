"""The 170 quadratic quotient: remove all finite and infinite chart artifacts.
Run from MF-01 with tmp/deps on PYTHONPATH. All checks except the logged
h5-unit test are independent of the multi-layer elimination program.
"""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.quad170 import independent
if not __debug__:raise RuntimeError("enable assertions")

from verify_ordinary27_zero import data_gen,prod,conv,root,write13,wt
from verify_ordinary27_linear import degree
from math import comb
T,F,L,j,eta,q,P=data_gen(3)
z,a,b,c,d,e,g=T.gens()
one=z**0;nil=0*z
W=P[:10]
h=root(P,16)
V=[one]
for _ in range(5):V=prod(V,W,min(len(V)+8,45))
C=root(h,8);C3=prod(C,prod(C,C,7),7)
I=[nil]+[C3[i]/(i+1)for i in range(7)]
Z=[one,-3*z,3*z*z,-z**3]
M=prod(Z,V,10)
K=prod(I,M,7);delta=K[4]
U=[nil]*4+[sum((2*(3-i)*h[i]*comb(i-n-1,2)*z**(11+n-i) for i in range(n+3,16)),nil)for n in range(4,11)]
S=[delta*u for u in U]
S[3]=-conv(K,U,7)
psi=conv(M,S,7)
fn=[delta*z**11*2*(3-i)*h[i]+conv(Z,S,i)for i in range(7)]
def sq(x):return x.compose(1+nil,2*a-1,a*a+2*b-2*a,2*a*b-a*a-2*b,b*b-2*a*b,-b*b,nil)

chi=conv(V,fn,20)
def nonsquare(x):
 return x.compose(nil,2*a,a*a+2*b-1,2*a*(b-1),b*b-a*a-2*b,-2*a*b,-b*b)

def unit(variant=None):
 p=here/"k3_h5.txt"
 forms=list(F.values())+[L[0],h[5]]
 prev=p.read_bytes() if p.exists() else None
 write13(p,forms,wt)
 if prev is not None:assert p.read_bytes()==prev
 tag='down'+(variant or '')+'13'
 log=here/('k3_h5_n39_'+tag+'.log')
 if variant is not None:
  data=subprocess.check_output(['tmp/'+tag+'.exe',str(p),'6','39','1','123456','7','eg:0605600'],text=True,timeout=28)
  log.write_text(data,encoding='utf8')
 else:data=log.read_text(encoding='utf-8-sig')
 assert 'pass 0 new 1750 terms 1701454 first 6' in data
 assert data.splitlines()[-1]=='variable 6 unit at weight 6'
 print('h5 nonzero on the original open chart.')

def equations():
 assert {**F,20:L[0]}==independent(T)
 assert h[5].derivative(5)==7*one and not h[5].derivative(6)
 assert conv(K,S,7)==0 and conv(V,fn,7)==psi
 assert [degree(x)for x in (delta,psi,chi)]==[3,21,34]
 assert not any(delta*z**11*2*(3-i)*h[i]+conv(Z,S,i)for i in range(7,11))
 # The missing coefficients of theta(H*W^6) are formal identities.
 W6=prod(V,W,39)
 HH=prod(h,W6,39)
 N=[sum(((i-2*(n-i))*W[i]*h[n-i]for i in range(max(0,n-16),min(n+1,10))),nil)for n in range(26)]
 for n in range(40):
  assert n*HH[n]==-conv(V,N,n)/2
 print('theta identity, both missing coefficients, and high rows checked.')

def boundaries():
 # The two isolated points fail L4 already.
 for pt in ((2,8,11,6,0,7),(10,10,4,7,12,0)):
  assert int(L[0](1,*pt))==10
 assert not h[5].compose(one,-2*a,a*a,nil,nil,nil,nil)
 f0,p0,q0=map(sq,(F[9],psi,chi))
 r=f0.resultant(p0,2)
 s=f0.resultant(q0,2)
 assert r.degrees()[1]==34 and r.gcd(s)==1
 print('Finite square chart: first resultant degree 34; gcd = 1.')
 assert nonsquare(h[5])==8*a
 f,p,q=map(nonsquare,(F[9],psi,chi))
 assert not f%a and not p%a and not q%(a*a)
 f,p,q=f//a,p//a,q//(a*a)
 r=f.resultant(p,1)
 s=f.resultant(q,1)
 assert r.gcd(s)==(b+1)**2
 assert f.subs({'b':-1}).gcd(p.subs({'b':-1})).gcd(q.subs({'b':-1}))==1
 print('z=0 nonsquares: gcd of resultants is (B+1)^2; direct gcd at B=-1 is 1.')

def normalized():
 # Variable slots here are (z,a,b,c,d,g), h5 is set to 1.
 ee=e+(1-h[5])/7
 assert not ee.derivative(5)
 vv=(z,a,b,c,d,ee,g)
 assert h[5].compose(*vv)==one
 out=[p.compose(*vv)for p in list(F.values())+[L[0],psi,chi]]
 for p,w0 in zip(out,(9,17,18,19,21,25,20,21,34)):
  assert not p.degrees()[5]
  assert all((w0-sum(x*y for x,y in zip(m,wt)))%5==0 for m in p.monoms())
 return ee,out

if __name__=='__main__':
 unit('cross' if '--cross' in sys.argv else '' if '--rerun' in sys.argv else None)
 equations()
 boundaries()
 ee,out=normalized()
 print('Nine normalized rows:',[(u.total_degree(),len(u))for u in out])

