"""170 quartic gate over F13. All polynomial rows have weight <= 13.
The two bottom substitutions are independently checked by direct convolution.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__:raise RuntimeError('enable assertions')
from ordinary27_five import transform
from verify_ordinary27_zero import root,prod,conv,wt,data_gen
from flint import nmod_mat,nmod_poly
from random import Random
T,F,L,j,eta,q,P=data_gen(3)
z,a,b,c,d,e,g=T.gens()
one=z**0;zero=0*z
r=L[0];H=root(P,16);C=root(H,8);W=P[:10]
A,U,N,ch=transform(C,L)
J=ch(j)
Theta=F[9].derivative(6)
W5=[one]
for i in range(5):W5=prod(W,W5,6)
ci=[one]
for i in range(1,6):ci.append(-sum(C[k]*ci[i-k]for k in range(1,i+1)))
gamma=g*z**13
anchors=H[13:17]+[gamma]
def from_V(s,H13,H14,H15,H16,ga):
 K=[zero]*13+[H13,H14,H15,H16]
 V=[zero,6*s,W[1]*s]
 for i in range(3,6):
  V.append(2*(i-3)*ga*H[i]+sum(((3*j-2*i-38)*W[j]*K[19+i-j]for j in range(i+3,10)),zero))
 R=prod(W,[conv(W5,V,i)/(7-i)for i in range(6)],5)
 D=prod(R,ci,5)
 assert D[1]==s and D[2]==s*C[1]/2
 A1,U1,_,_=transform(C,D[1:5])
 assert 4*A1==V[3] and U1==-2*Theta*s+6*W[1]*A1+9*V[4]
 # From i=7 on, 19+i >= 26 forces one factor into the last four places.
 def low(i):
  return sum((1 if 2*k==19+i else 2)*H[19+i-k]*K[k]for k in range((20+i)//2,17))-conv(C,D,i)
 E=ch([low(7),low(8),low(10)-C[1]*low(9)/2])
 return (A1,U1,*E)
def splitZ(p):
 assert not p%(z*z)
 p=p//(z*z)
 q=p.subs({'z':0})
 assert not q%e
 return (p-q)//z,q//e
astar,ustar,*_=from_V(zero,*anchors)
az,ae=splitZ(astar); uz,ue=splitZ(ustar)
def Q(s,t,l):
 # t=z^3 s/r and l=e z^2 s/r
 return az*t+ae*l,uz*t+ue*l-2*Theta*s
def core(x,y,v,d0,E,F0,Qh,Qd,Qh2,J,N):
 A1,U1,a1,b1,c1=E
 A2,U2,a2,b2,c2=F0
 j0,n,m=J
 return [j0*x-a1+A2,n*x-b1+U2,m*x-c1+N*v+Qh[1],
         j0*y-2*a2+2*Qd[0],n*y-2*b2+2*Qd[1],
         m*y-2*c2+2*N*d0+2*Qh2[1]]
def formula(vec,full,compact=False):
 it=iter(vec)
 x=next(it);y=next(it);v=next(it);d0=next(it)if full else zero
 rows=[]
 def source(s):
  if compact:
   tail=[next(it)for i in range(5)]
   rows.extend(r*t-s*u for t,u in zip(tail,anchors))
  else:
   k=next(it);tail=[next(it)for i in range(5)]
   rows.append(r*k-s)
   rows.extend(t-k*u for t,u in zip(tail,anchors))
  return from_V(s,*tail)
 def short(s):
  t=next(it);l=next(it)
  rows.extend([r*t-z**3*s,z*l-e*t])
  return Q(s,t,l)
 E=source(y)
 F0=source(v)
 h=E[2]-J[0]*x
 Qh=short(h)
 if full:
  Qd=short(d0)
  Qh2=short(F0[2]-J[0]*y/2)
 else:
  Qd=Qh2=(zero,zero)
 assert next(it,None)is None
 rows.extend(core(x,y,v,d0,E,F0,Qh,Qd,Qh2,J,N)[:6 if full else 3])
 return rows
def matrix(full=True,compact=False):
 weights=[-4,0,4]+([8]if full else [])
 rw=[]
 for n in (0,4):
  ww=[n-20+i for i in (0,13,14,15,16,19)]
  if compact:
   weights.extend(ww[1:]);rw.extend([n+i for i in (13,14,15,16,19)])
  else:
   weights.extend(ww);rw.extend([n,*ww[1:]])
 for n in ((6,8,10) if full else (6,)):
  weights.extend([n-17,n-13]);rw.extend([n+3,n-12])
 rw.extend([6,7,9]+([10,11,13]if full else []))
 L=len(weights)
 cols=[]
 for i in range(L):cols.append(formula([one if i==j else zero for j in range(L)],full,compact))
 M=list(zip(*cols))
 assert len(M)==len(rw)
 for row,h in zip(M,rw):
  for val,w in zip(row,weights):
   assert not val or h-w<=20
   assert all(sum(k*v for k,v in zip(m,wt))==h-w for m in val.monoms())
 if compact:
  row2=[max(w-v for x,v in zip(row,weights)if x)for row,w in zip(M,rw)]
  M=[[(x*z**(u-w+v)if x else zero)for x,v in zip(row,weights)]for row,w,u in zip(M,rw,row2)]
  rw=row2;weights=[0]*L
  for row,w in zip(M,rw):
   assert all(sum(k*v for k,v in zip(m,wt))==w for val in row for m in val.monoms())
 print('full',full,'compact',compact,'rows',len(M),'cols',L,'terms',sum(len(x)for row in M for x in row),
       'max row / coefficient',max(rw),max(h-w for row,h in zip(M,rw)for val,w in zip(row,weights)if val))
 return M,rw,weights
def test_raw():
 assert all(not x for x in P[26:])
 assert astar==z**3*az+e*z*z*ae and ustar==z**3*uz+e*z*z*ue
 assert from_V(r,*anchors)==(astar,ustar-2*Theta*r,*from_V(r,*anchors)[2:])
 for i in range(7,11):
  assert conv(H,H,i+19)==sum((1 if 2*k==19+i else 2)*H[19+i-k]*H[k]for k in range((20+i)//2,17))
 # Use actual raw high points with e or g zero; neither is inverted here.
 for seed in ((2,8,11,6,0,7),(10,10,4,7,12,0)):
  for v in range(1,13):
   pt=[v]+[x*pow(v,k,13)%13 for k,x in enumerate(seed,1)]
   assert all(not x(*pt)for x in F.values()) and r(*pt)
   assert all(x(*pt)==y(*pt)for x,y in zip(from_V(r,*anchors),(A,U,*ch(eta))))
 print('both seeds and all 12 scalings checked')
def test_matrix(M,full):
 for seed in ((2,8,11,6,0,7),(10,10,4,7,12,0)):
  pt=[1,*seed]
  rv=int(r(*pt));iv=pow(rv,-1,13)
  js=[int(x(*pt))for x in J]
  es=[int(x(*pt))*iv%13 for x in ch(eta)]
  qs=[int(x(*pt))*iv*iv*7%13 for x in ch(q)]
  m=nmod_mat([[int(x(*pt)) for x in row]for row in M],13)
  low=[[js[i],-es[i],qs[i],0]for i in range(3)]+[[0,js[i],-2*es[i],2*qs[i]]for i in range(3)]
  if not full:low=[row[:3]for row in low[:3]]
  l=nmod_mat(low,13)
  assert m.ncols()-m.rank()==l.ncols()-l.rank()
def random_gate():
 rng=Random(1701313);get=lambda:rng.randrange(13)
 pos=cnt=0
 for i in range(3000):
  a1,u1,n0=get(),get(),get()
  js=[get()for _ in range(3)]
  if not(a1 or u1) or not any(js):continue
  es=[get()for _ in range(3)];qs=[a1,u1,n0+a1*u1]
  if i%3==0:
   w=rng.randrange(1,13)
   es=[(p*w+q*pow(2*w,-1,13))%13 for p,q in zip(js,qs)]
  def col(x,y,v,d):
   F=lambda s:[s*a1,s*u1]+[e*s for e in es]
   Q=lambda s:[a1*s,u1*s]
   return core(x,y,v,d,F(y),F(v),Q(es[0]*y-js[0]*x),Q(d),Q(es[0]*v-js[0]*y*7),js,n0)
  M=nmod_mat([col(*(1 if i==j else 0 for i in range(4)))for j in range(4)],13)
  P=[nmod_poly([v,-2*e,2*j],13)for j,e,v in zip(js,es,qs)]
  root=P[0].gcd(P[1]).gcd(P[2]).degree()>0
  assert (M.rank()<4)==root
  pos+=root;cnt+=1
 print('synthetic common-root checks',cnt,'positive',pos)
if __name__=='__main__':
 test_raw()
 for full in (False,True):
  for compact in (False,True):
   M,rw,cw=matrix(full,compact)
   test_matrix(M,full)
 random_gate()

