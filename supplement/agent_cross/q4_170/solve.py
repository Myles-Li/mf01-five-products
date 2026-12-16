"""Rational reconstruction and exact vector-valued tests over F13[s].
Only discovery uses individual column probes. The final identities are
checked on every pivot column. T=6+s throughout.
"""
from pathlib import Path
from time import perf_counter
import os,ctypes,sys
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']=os.environ['MKL_NUM_THREADS']='1'
from flint import nmod_poly,ctx
import numpy as np
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
base=Path(__file__).resolve().parent
n=2046;w=29766;u=29758;N=59534;m=29796;rho=m-u-1
stream=base/'vseries.bin'
def poly(x):return nmod_poly(x,13)
X=poly([0,1]);I=poly([1]);O=poly([])
def monic(x):return x/int(x.leading_coefficient())
def vals(x):return np.asarray([int(y) for y in x],dtype=np.uint8)
def chunks(count):
 with stream.open('rb')as file:
  for l in range(0,count,512):
   size=min(512,count-l)
   a=np.fromfile(file,dtype=np.uint8,count=size*n*3).reshape(size,n//2,6)
   yield l,size,a
def readcol(j):
 assert 0<=j<n
 data=np.empty((6,N),dtype=np.uint8)
 for l,size,a in chunks(N):data[:,l:l+size]=((a[:,j//2,:]>>(4*(j%2)))&15).T
 assert np.max(data)<13
 return [poly(v.tolist())for v in data]
def matmul(M,N):
 a,b,c,d=M;e,f,g,h=N
 return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def apply(M,a,b):return (M[0]*a+M[1]*b,M[2]*a+M[3]*b)
def hgcd(A,B,h):
 a=A.degree()
 if B.degree()<h:return I,O,O,I
 if a-h<64:
  v,b,c,d=I,O,O,I
  while B.degree()>=h:
   q,r=divmod(A,B)
   A,B=B,r
   v,b,c,d=c,d,v-q*c,b-q*d
  return v,b,c,d
 t=(a+h+1)//2
 k=2*t-a
 M=hgcd(A.right_shift(k),B.right_shift(k),t-k)
 A,B=apply(M,A,B)
 assert B.degree()<t
 if B.degree()<h:return M
 q,r=divmod(A,B)
 v,b,c,d=M
 M=(c,d,v-q*c,b-q*d)
 if r.degree()<h:return M
 k=max(0,2*h-B.degree())
 L=hgcd(B.right_shift(k),r.right_shift(k),h-k)
 return matmul(L,M)
def reconstruct(f):
 A=X**N
 M=hgcd(A,f,u+1)
 r,d=apply(M,A,f)[1],M[3]
 assert d and r.degree()<=u and d.degree()<=w
 g=r.gcd(d)
 r,d=r//g,d//g
 assert int(d[0]) and d.mul_low(f,N)==r
 return monic(d)
def tails(rels):
 # Each row is a dict i: polynomial for a linear combination of six
 # series rows. Test exactly coefficients s^29759 through s^29795.
 assert all(x.degree()<=w for r in rels for x in r.values())
 ans=np.zeros((len(rels),rho,n),dtype=np.int32)
 keys={i for r in rels for i in r}
 # Each product is at most 144. Each sum of m products is < 2^24.
 # The six separate sums are added as integers.
 for i in sorted(keys):
  use=[j for j,r in enumerate(rels)if i in r and r[i]]
  if not use:continue
  coeff=np.zeros((len(use),m+1),dtype=np.float32)
  for k,j in enumerate(use):
   v=vals(rels[j][i])
   coeff[k,:len(v)]=v
  A=np.zeros((len(use)*rho,n),dtype=np.float32)
  hi=max(rels[j][i].degree()for j in use)
  for l,size,a in chunks(m):
   positions=np.arange(u+1,m)[:,None]-np.arange(l,l+size)
   if np.min(positions)>hi:continue
   B=np.ascontiguousarray(coeff[:,np.where(positions>=0,positions,m)].reshape(len(use)*rho,size))
   V=np.empty((size,n),dtype=np.float32)
   V[:,0::2]=a[:,:,i]&15
   V[:,1::2]=a[:,:,i]>>4
   assert np.max(V)<13
   A+=B@V
  assert np.max(A)<2**24
  ans[use]+=A.reshape(len(use),rho,n).astype(np.int32)
 return ans%13
def log(*args):print(*args,'seconds',round(perf_counter()-t0,3),flush=True)
def lcm(a,b):return monic((a//a.gcd(b))*b)
def show(name,p):
 print(name,'degree',p.degree(),'linear roots',[(int(x),k)for x,k in p.roots()] if p.degree()<=400 else 'large',flush=True)
def save(name,polys):
 with (base/name).open('wb')as f:
  for p in polys:
   assert p.degree()<=w
   z=np.zeros(w+1,dtype=np.uint8)
   z[:len(p)]=vals(p)
   f.write(z.tobytes())
def load(name):
 b=np.fromfile(base/name,dtype=np.uint8).reshape(-1,w+1)
 assert np.max(b)<13
 return [poly(a.tolist())for a in b]
def compute():
 assert stream.stat().st_size==N*n*3
 d0=I;cols=[]
 j=0
 while True:
  f=readcol(j)[0]
  a=reconstruct(f)
  d0=lcm(d0,a)
  cols.append(j)
  log('denominator of first row',j,a.degree(),d0.degree())
  v=tails([{0:d0}])
  if not np.any(v):break
  j=int(np.argwhere(v)[0,-1]);assert j not in cols
 assert d0.degree()<=w
 log('first row denominator passes all columns',d0.degree())
 save('d0.coeff',[d0])
 d=d0
 while True:
  v=tails([{i:d}for i in range(1,6)])
  if not np.any(v):break
  i,_,j=map(int,np.argwhere(v)[0])
  e=reconstruct(readcol(j)[i+1])
  new=lcm(d,e)
  assert d.degree()<new.degree()<=w
  d=new
  log('enlarged denominator',i+1,j,e.degree(),d.degree())
 log('common denominator passes all columns',d.degree())
 assert not d%d0
 h=d
 C=[O]*5
 for j in cols:
  F=[d.mul_low(x,N)for x in readcol(j)]
  assert max(x.degree()for x in F)<=u
  v,a,b=h.xgcd(F[0])
  h=v
  C=[(a*c+b*x)%d for c,x in zip(C,F[1:])]
  log('projection combination',j,h.degree())
 assert h==d//d0
 H=[h]*5
 save('initial.coeff',[d0,d,*H,*C])
 while True:
  v=tails([{0:-c,i+1:h}for i,(c,h)in enumerate(zip(C,H))])
  log('coordinate residual nonzero counts',np.count_nonzero(v,axis=(1,2)).tolist())
  if not np.any(v):break
  i,_,j=map(int,np.argwhere(v)[0])
  fs=readcol(j)
  n0=d.mul_low(fs[0],N)
  changed=False
  for i in range(5):
   num=d.mul_low(fs[i+1],N)
   E=(H[i]*num-C[i]*n0)%d
   if not E:continue
   a=d//d.gcd(E)
   H[i]=H[i]*a%d;C[i]=C[i]*a%d
   log('correction',i+1,j,'degree',a.degree(),'new exceptions',d0.gcd(H[i]).degree())
   changed=True
  assert changed
 save('final.coeff',[d0,d,*H,*C])
 log('all polynomial identities pass')
 return d0,d,H,C
def verify():
 d0,d,*u0=load('final.coeff')
 H,C=u0[:5],u0[5:]
 assert len(H)==len(C)==5 and d0 and d and not d%d0
 assert not np.any(tails([{0:d0}]))
 assert not np.any(tails([{0:-c,i+1:h}for i,(c,h)in enumerate(zip(C,H))]))
 log('all polynomial identities pass')
 return d0,d,H,C
def remove(f,g):
 while True:
  q=f.gcd(g)
  if q.degree()<1:return f
  f=f//q
def decide(d0,d,H,C):
 m=d0
 for h in H:m=remove(m,h)
 E=d0//m
 show('unresolved factors from coordinate denominators',E)
 print('T values',sorted(((int(a)+6)%13,k)for a,k in E.roots()),flush=True)
 if m.degree()<=0:return E
 z,c,d,e,g=[(h.xgcd(m)[1]*s)%m for h,s in zip(H,C)]
 a=1+z
 b=6+X
 save('coords.coeff',[m,z,c,d,e,g])
 from math import comb
 def mul(A,B,n):
  R=[O]*(n+1)
  for j,x in enumerate(A[:n+1]):
   for k,y in enumerate(B[:n+1-j]):
    if x and y:R[j+k]=R[j+k]+x*y
  return [v%m for v in R]
 def root(A,n):
  v=[I]
  for j in range(1,n+1):
   v.append(((A[j]-sum((v[k]*v[j-k]for k in range(1,j)),O))*7)%m)
  return v
 Y=[I]
 for i in range(17):Y.append((-Y[-1]*z)%m)
 Q=[I,a,b,c,d,e]
 P=mul([comb(17,i)*y for i,y in enumerate(Y)],Q,32)
 P[6]=(P[6]+g)%m
 P[19]=(P[19]+2*Y[13]*g)%m
 qval=sum((y*((-1)**(5-i))*Y[5-i]for i,y in enumerate(Q)),O)%m
 ok=m
 for f in [z,g,e,qval]:
  ok=remove(ok,f)
 log('degree after open conditions',ok.degree(),'of',m.degree())
 S=root(P,16);B=root(S,8)
 G=[(x-y)%m for x,y in zip(mul(S,S,32),P)]
 J=[(x-y)%m for x,y in zip(mul(B,B,13),S)]
 assert not any(G[:17]+J[:9])
 L=[]
 for i in range(4):L.append((G[20+i]-sum((B[i-j]*L[j]for j in range(i)),O))%m)
 E1=[(v-w)%m for v,w in zip(G[20:30],mul(B,L,9))]
 assert not any(E1[:4])
 for f in [J[9],G[17],G[18],G[19],(L[1]-7*B[1]*L[0])%m,(E1[5]-B[1]*E1[4])%m]:
  ok=ok.gcd(f)
 log('degree after high rows',ok.degree())
 def proj(u):
  b=[(u[i]-B[i]*u[0])%m for i in range(6)]
  return [b[2],b[3],(b[5]-7*B[1]*b[4])%m]
 j,t,q=proj(J[8:]),proj(E1[4:]),proj(mul(L,L,5))
 det=sum((((t[i-2]*q[i-1]-q[i-2]*t[i-1])%m)*j[i]for i in range(3)),O)%m
 ok=ok.gcd(det)
 show('remaining after determinant',ok)
 save('residual.coeff',[E,ok])
 log('residual factors stored',E.degree(),ok.degree())
 return E*ok
if __name__=='__main__':
 t0=perf_counter()
 if '--resume' in sys.argv:
  d0,d,*F=load('final.coeff');args=d0,d,F[:5],F[5:]
 elif '--check' in sys.argv:args=verify()
 else:args=compute()
 v=decide(*args)
 show('combined residual',v)
