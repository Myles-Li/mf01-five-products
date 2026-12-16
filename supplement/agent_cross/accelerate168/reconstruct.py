"""Adaptive rational reconstruction from right probes over F13[s].
Only a search. Every candidate must pass the independent direct verification."""
import os,ctypes,sys
from pathlib import Path
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
if not __debug__:raise RuntimeError()
from flint import nmod_poly as Poly,ctx
from time import perf_counter
from struct import unpack
ctx.threads=1
t0=perf_counter()
def log(*x):print(*x,'elapsed',round(perf_counter()-t0,3),flush=True)
def poly(x):return Poly(x,13)
X=poly([0,1]);I=X**0;O=X*0
def monic(x):return x/int(x.leading_coefficient())
def lcm(a,b):return monic((a//a.gcd(b))*b)
def hgcd(A,B,h):
 d=A.degree()
 if B.degree()<h:return I,O,O,I
 if d-h<96:
  a,b,c,e=I,O,O,I
  while B.degree()>=h:
   q,r=divmod(A,B);A,B=B,r
   a,b,c,e=c,e,a-q*c,b-q*e
  return a,b,c,e
 t=(d+h+1)//2;k=2*t-d
 a,b,c,e=hgcd(A.right_shift(k),B.right_shift(k),t-k)
 A,B=a*A+b*B,c*A+e*B
 assert B.degree()<t
 if B.degree()<h:return a,b,c,e
 q,r=divmod(A,B);a,b,c,e=c,e,a-q*c,b-q*e
 if r.degree()<h:return a,b,c,e
 k=max(0,2*h-B.degree())
 w,x,y,z=hgcd(B.right_shift(k),r.right_shift(k),h-k)
 return w*a+x*c,w*b+x*e,y*a+z*c,y*b+z*e
def reconstruct(f,n,num,den):
 a,b,c,d=hgcd(X**n,f,num+1)
 r=d.mul_low(f,n)
 h=d.gcd(r);r,d=r//h,d//h
 if not d[0] or d.degree()>den or r.degree()>num or d.mul_low(f,n)!=r:
  log('more coefficients needed, have',n,'limits',num,den)
  raise SystemExit(2)
 return monic(d)
def readmeta(meta):
 with Path(meta).open()as f:
  n,m,t,B,D=map(int,f.readline().split())
  p=list(map(int,f.readline().split()));cw=list(map(int,f.readline().split()));rw=list(map(int,f.readline().split()))
 assert t==7 and (len(p),len(cw),len(rw))==(n,m,n+t)
 delta=sum(rw[:n])-sum(cw[k]for k in p)
 return n,m,B,delta//2,(delta+max(rw[n:])-min(rw[:n]))//2
def loadtrace(name,n,m,B):
 with open(name+'.state','rb')as f:g=unpack('<9i',f.read(36))
 assert g[:5]==(0x175544,1,n,m,B)
 count,R=g[5:7]
 v=Path(name).read_bytes()[:count*7*R]
 assert len(v)==count*7*R and max(v)<13
 for j in range(R):yield [poly(list(v[i*R+j::7*R]))for i in range(7)],count
def run(meta,dest,files):
 n,m,B,W,U=readmeta(meta)
 P=[pair for name in files for pair in loadtrace(name,n,m,B)]
 N=min(c for _,c in P)
 log('trace terms',N,'probes',len(P),'bounds',W,U)
 if N>=U+W+1:num,den=U,W
 else:num=den=(N-65)//2
 if min(num,den)<1:raise SystemExit(2)
 P=[ [f.truncate(N)for f in v]for v,_ in P ]
 d0=I
 for row in P:
  if d0.mul_low(row[0],N).degree()>num:d0=lcm(d0,reconstruct(row[0],N,num,den))
 log('first denominator',d0.degree())
 d=d0
 for i in range(1,7):
  for row in P:
   if d.mul_low(row[i],N).degree()>num:
    d=lcm(d,reconstruct(row[i],N,num,den))
    log('enlarged by target',i,d.degree())
 if d.degree()>den:raise SystemExit(2)
 log('common denominator',d.degree())
 Y=[[d.mul_low(f,N)for f in r]for r in P]
 if max(f.degree()for row in Y for f in row)>num:raise SystemExit(2)
 h=d;C=[O]*6
 for y in Y:
  h,u,v=h.xgcd(y[0]);C=[(u*z+v*f)%d for z,f in zip(C,y[1:])]
 assert h*d0==d
 H=[]
 for i in range(6):
  g=d
  for y in Y:g=g.gcd((h*y[i+1]-C[i]*y[0])%d)
  k=d//g
  H.append(h*k);C[i]=(C[i]*k)%d
  assert H[i] and not d%H[i]
 for y in Y:
  assert not (d0*y[0])%d
  for i in range(6):assert not (H[i]*y[i+1]-C[i]*y[0])%d
 good=d0
 for a in H:
  while (g:=good.gcd(a)).degree()>0:good=good//g
 bad=d0//good
 log('usable degree',good.degree(),'unresolved',bad.degree(),'exception roots in b',
     sorted(((int(s)+B)%13,e)for s,e in bad.roots())if bad.degree()<=2048 else 'large')
 with Path(dest).open('wb')as out:
  for f in (d0,d,*H,*C):
   assert f.degree()<=W
   out.write(bytes(map(int,f)));out.write(bytes(W+1-len(f)))
 log('candidate written',dest,'width',W+1,'requires all-column verification')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3:])

