"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.cut170 import *
from agent_five.module170 import M5,sig,Z0
from flint import nmod_poly as NP
X=NP([0,1],13)
O=NP([],13);I=NP([1],13)
def univar(f,i):
 assert all(sum(m)==m[i]for m in f.monoms())
 v=[0]*(f.degrees()[i]+1)
 for m,x in f.to_dict().items():v[m[i]]=int(x)
 return NP(v,13)
def norm(f):return f*pow(int(f[f.degree()]),-1,13)
def inverse(f,m):
 u,v,_=f.xgcd(m)
 assert u==I
 return v%m
def ev(f,vals,m):
 v=[[(I if not j else pow(x,j,m))for j in range(n+1)] for x,n in zip(vals,f.degrees())]
 out=O
 for alpha,c0 in f.to_dict().items():
  p=int(c0)*I
  for j,k in enumerate(alpha):
   if k:p=(p*v[j][k])%m
  out=out+p
 return out
def at(f,A,tau,m):
 # Q=(x-tau)(x^2+A x+B)^2, t=b-a^2. Use B=(t+3A^2-2A tau+tau^2)/2.
 return ev(f,[A,tau,X,O,O,O,O],m)
def initial(f,m):
 v=[O]*(f.degrees()[0]+1)
 for power,x in f.to_dict().items():
  i,_,k,*rest=power
  assert not any(rest)
  v[i]=v[i]+int(x)*pow(X,k,m)
 return v
def normalize(v,m):
 while v and not v[-1]:v.pop()
 if not v:return v
 inv=inverse(v[-1],m)
 return [(x*inv)%m for x in v]
def common(f,p,m):
 f,p=normalize(initial(f,m),m),normalize(initial(p,m),m)
 while p:
  while len(f)>=len(p):
   for i,r in enumerate(p):f[i+len(f)-len(p)]=(f[i+len(f)-len(p)]-f[-1]*r)%m
   while f and not f[-1]:f.pop()
  f,p=p,normalize(f,m)
 assert len(f)==2
 return -f[0]
def coeff(A,tau):
 B=(b+3*A*A-2*A*tau+tau*tau)/2
 return one,2*A-tau,A*A+2*B-2*A*tau,2*A*B-(A*A+2*B)*tau,B*B-2*A*B*tau,-B*B*tau,nil
def deep(f):return f.compose(one,-2*a,a*a,nil,nil,nil,nil)
def start(f):return f.compose(*coeff(z,a))
f,p=start(F[9]),start(psi)
f0,p0=f.compose(z,one,b,nil,nil,nil,nil),p.compose(z,one,b,nil,nil,nil,nil)
ds=norm(univar(f0.resultant(p0,0),2))
dd=norm(univar(deep(psi).resultant(b+3*a*a,1),2))
assert ds.degree()==34 and dd.degree()==7 and (ds*dd).gcd((ds*dd).derivative())==1
fa,ft=f.derivative(0),f.derivative(1)
pa,pt=p.derivative(0),p.derivative(1)
def lift(m):
 A,tau=common(f0,p0,m),I
 for j in (2,4,8,13):
  q=m**j
  u,v,x1,x2,y1,y2=[at(g,A,tau,q)for g in (f,p,fa,ft,pa,pt)]
  h=inverse((x1*y2-x2*y1)%q,q)
  A=(A-(u*y2-v*x2)*h)%q
  tau=(tau-(v*x1-u*y1)*h)%q
  assert not at(f,A,tau,q) and not at(p,A,tau,q)
 assert (tau-1).gcd(q)==m and (tau-1)**13%q==0
 return q,[at(g,A,tau,q) for g in coeff(z,a)]
def jets():
 pairs=[]
 for m,k in ds.factor()[1]:
  assert k==1
  pairs.append(lift(m))
 f0=deep(psi).compose(nil,z,nil,nil,nil,nil,nil)
 for m,k in dd.factor()[1]:
  assert k==1
  u=common(f0,b+3*z*z,m)
  pairs.append((m,[I,-2*u,u*u%m,O,O,O,O]))
 D=ds**13*dd
 assert D.degree()==449
 vals=[O]*7
 for q,v in pairs:
  J=D//q
  idem=(J*inverse(J,q))%D
  vals=[(x+y*idem)%D for x,y in zip(vals,v)]
 assert vals[2]-X==vals[1]**2%D
 return D,vals

from agent_five.qr81_project import wt as wk,compress
import struct
def vectors(D,v):
 m0=ev(M5,v,D)
 pols=(v[3],v[4],m0,v[6])
 bas=[tuple(map(int,s.split()))for s in (here/'qr81_basis.txt').read_text().splitlines()]
 assert len(bas)==81
 def mon(m):
  y=I
  for p,k in zip(pols,m):y=(y*pow(p,k,D))%D
  return y
 ms=[mon(m)for m in bas]
 ids=compress(1)[3]
 phi=[(ms[j]*pow(v[1],int(k-wk[j]),D))%D for k,j in ids]
 gi=ids.index((6,bas.index((0,0,0,1))))
 assert phi[0]==I and phi[gi]==O and len(phi)==1539
 return ms,phi,gi

def check_raw(data,N,ms,D,powers):
 # Evaluate every packed coefficient on the same one-variable parameter ring.
 values={}
 for i,j,u,r,s,x in struct.iter_unpack('6B',data):
  values[i,j]=values.get((i,j),O)+x*powers[r,s]
 out=[O]*N
 for (i,j),v in values.items():out[i]=out[i]+(v*ms[j])%D
 return out

def export(q):
 row=[int(i) for i in q.coeffs()]
 assert len(row)<=449
 return bytes(row+[0]*(449-len(row)))
def audit():
 D,v=jets()
 for q in [*F.values(),L[0],psi]:assert not ev(q,v,D)
 ms,phi,gi=vectors(D,v)
 print('Verified the original high rows over the whole length',D.degree(),'g index',gi)
 powers={(r,s):pow(v[1],r,D)*pow(v[2],s,D)%D for r in range(52)for s in range((51-r)//2+1)}
 M=ev(M5,v,D)
 with (here/'qr81_matrix.bin').open('rb')as f:
  f.read(81+41)
  for A,n in [(v[3],81),(M,81),(O,41)]:
   data=f.read(struct.unpack('<i',f.read(4))[0])
   y=check_raw(data,n,ms,D,powers)
   assert y==[(x*A)%D for x in ms[:n]]
 print('81-column matrices agree on all jets')
 vv=check_raw((here/'qr35.bin').read_bytes(),3,ms,D,powers)
 assert vv[1]==vv[0]*v[3]%D and vv[2]==vv[0]*M%D
 inv=inverse(vv[0],D)
 assert (vv[0]*inv)%D==I
 print('New weight-46 row gives a unit modulo D.')
 body=b''.join(map(export,[D-X**449,*v,vv[0],inv,*phi]))
 path=here/'qr35_jets.bin'
 if path.exists():assert path.read_bytes()==body
 else:path.write_bytes(body)
 from hashlib import sha256
 print('packed D-X^449, raw coordinates, unit, inverse, phi; SHA256',sha256(body).hexdigest())
if __name__=='__main__':audit()

