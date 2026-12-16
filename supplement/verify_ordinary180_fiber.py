"""Uniform size of the score 180 fiber over z=1 and any a,b in F13bar."""
from pathlib import Path
from flint import nmod_mat
import subprocess, sys
if not __debug__:raise RuntimeError("enable assertions")
from verify_ordinary27_zero import *
T,F,L,J,E,q,P=data_gen(1)
z,a,b,c,d,e,g=T.gens()
D=F[9].derivative(6)
G0=D*g-F[9]

eps=(10*z+9*a)*d+e
def shift(f):return f.compose(z,a,b,c,d,eps,g)
def top(f,n=None):
 vec=f.to_dict()
 wt=lambda m:2*m[4]+m[5]+3*m[6]
 if n is None:n=max(map(wt,vec))
 return T.from_dict({k:int(v)for k,v in vec.items()if wt(k)==n})
assert top(shift(G0))==-2*d*e

s=shift(G0)
st=s.subs({4:0})
K=(s-st+2*d*e)//d
assert not any(K.degrees()[4:])
def near(r):
 t=shift(r).compose(z,a,b,c,d,e,g*d)
 m=t.degrees()[4]
 p=t//d**m
 return m,p.compose(z,a,b,c,d,(K-D*g)/2,g)

A=near(F[19])[1]-(11*z+a)*near(F[18])[1]/6

R=F[19]-(11*z+a)*F[18]/6
def at1(f):
 return top(shift(f)).compose(z,a,b,c,d,-D*g/2,g).subs({4:1})
p,q=at1(F[17]),at1(R)

assert A==12*D+8*z**3+2*z**2*a
X=A*D-(8*A+D)*(4*A+4*D)
assert p==g*(8*A+D+D*g**2)
assert q==A+(4*A+4*D)*g**2
assert at1(F[18])==g*(6+8*g**2)
H=F[9].derivative(5)
def tc(x):return T.from_dict({m:int(t)for m,t in x.to_dict().items()if m[5]+m[6]==3}).subs({5:1})
def solve(x,i):
 return (T.gens()[i]-x/x.derivative(i))
b0=solve(tc(F[17]),2)
c0=solve(tc(F[18]).compose(z,a,b0,c,d,e,g),3)
d0=solve(tc(R).compose(z,a,b0,c0,d,e,g),4)
def sub(x):return x.compose(z,a,b0,c0,d0,e,g)
DD=sub(D)
p=sub(F[9].subs({5:0,6:0}))
j=sub(D*g+H)
def next2(x):
 t2=T.from_dict({m:int(t)for m,t in x.to_dict().items()if m[5]+m[6]==2}).subs({5:1})
 return sub(t2)*DD-p*sub(tc(x).derivative(6))

def vertical():
 assert [tc(f).derivative(i)for f,i in zip((F[17],F[18],R),(2,3,4))]==[6,6,6]
 assert all(not sub(tc(f))for f in (F[17],F[18],R))
 left,right=[j.subs({0:1}).resultant(next2(f).subs({0:1}),6)for f in (F[17],F[18])]
 assert left.gcd(right)==1
 print("Vertical exception resultants coprime",left.degrees()[1],right.degrees()[1])
def nonzero(replay):
 for name,f,tail in [('leadingA',A,'variable 6 unit at weight 12'),
                     ('leadingX',X,'zero monomial exponents z,e,g 22 1 1')]:
  path='tmp/'+name+'.txt'
  ref=Path(path).read_bytes() if Path(path).exists() else None
  write13(path,list(F.values())+[f],wt)
  if ref is not None:assert ref==Path(path).read_bytes()
  if replay:
   txt=subprocess.check_output(['tmp/pair13.exe',path,'6','43','1','123456','7','eg:0605600'],text=True)
  else:
   path=Path('tmp/'+name+'.log')
   txt=path.read_text(encoding='utf-16' if path.read_bytes()[:2]==b'\xff\xfe' else 'utf-8-sig')
  assert txt.splitlines()[-1]==tail
  print(name,tail,flush=True)
def check_degree():
 for f,w,n,k in [(F[17],7,2,17),(R,8,2,19),(F[18],9,3,18)]:
  assert max(2*m[4]+m[5]+3*m[6]for m in shift(f).monoms())==w
  assert max(m[5]+m[6]for m in f.monoms())==3 and f.degrees()[6]==n
  assert all(sum(i*j for i,j in zip(wt,m))==k for m in f.monoms())
 assert 3*23+3*25-9*5==99 and 3*23+3*27-9*5==105
 assert 19*99+18*105-18*19*4==3*801
 print("Leading forms and weights OK")

def small():
 def spec(f):
  pol=f.subs({0:0,1:0,2:0,3:1})
  G=G0.subs({0:0,1:0,2:0,3:1})/2
  return pol.compose(z,a,b,c,d,e,G)
 u,r,v=map(spec,[F[17],R,F[18]])
 assert all(t.degrees()[5]==3 for t in (u,r,v))
 # Nonzero scalar factors D^2, D^2, D^3 omitted.
 P=u.resultant(r,5)
 Q=u.resultant(v,5)
 assert P==12*d**18+5*d**15+12*d**9+4*d**3
 assert Q==7*d**18+10*d**15+7*d**12+d**9+3*d**6+3*d**3+5
 assert P.gcd(Q)==1
 def row(p,k):
  return [int(p.to_dict().get((0,0,0,0,i,0,0),0))for i in reversed(range(k+1))]
 U,V=row(P,18),row(Q,19)
 mat=[[0]*i+U+[0]*(18-i)for i in range(19)]+[[0]*i+V+[0]*(17-i)for i in range(18)]
 det=int(nmod_mat(mat,13).det())
 assert det
 print("Padded resultant determinant, ignoring unit factors",det)
if __name__=='__main__':
 vertical()
 check_degree()
 small()
 nonzero('--rerun' in sys.argv)
 print('Fiber bound',9*17*18*19//(3*4*5*6))

