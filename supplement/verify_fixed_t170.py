"""Direct certificate checks for the exceptional T values of score 170.
Only python-flint and stored certificates. No matrix search code.
"""
from flint import nmod_mpoly_ctx,ctx
from pathlib import Path
from math import comb
import sys,os
ctx.threads=1
if not __debug__:raise RuntimeError('keep assertions')
R=nmod_mpoly_ctx.get(tuple("tzLdg"),13)
t,z,L,d,g=R.gens()
O=t*0;I=O+1
V=nmod_mpoly_ctx.get(tuple("gzLd"),13)
gg,zz,LL,dd=V.gens()
def at0(f):return f.compose(0*gg,zz,LL,dd,gg)
weights=[0,3,6,9,12,15,18,6,12]
ztarget={i:(19 if i in (0,2)else 23 if i==10 else 16)for i in range(13)}
def mul(X,Y,k):
 result=[O]*(k+1)
 for i,a in enumerate(X[:k+1]):
  for j,b in enumerate(Y[:k+1-i]):result[i+j]+=a*b
 return result
def sqrt(X,n):
 Y=[I]
 for i in range(1,n+1):
  Y.append((X[i]-sum((Y[j]*Y[i-j]for j in range(1,i)),O))/2)
 return Y
def raw(T):
 a=1+z;b=I*T
 c=t-(8*z**3+12*z*z*a+11*z*a*a+6*z*b+10*a**3+3*a*b)/2
 Y=[comb(17,i)*(-z)**i for i in range(18)]
 e=L
 P=mul(Y,[I,a,b,c,d,e],32)
 P[6]+=g
 P[19]-=2*g*z**13
 S=sqrt(P,16);B=sqrt(S,8)

 G=[a-b for a,b in zip(mul(S,S,25),P)]
 J=mul(B,B,9)[9]-S[9]
 r=J.subs({'g':0})/2
 assert J==2*(t*g+r)
 q=[]
 for i in range(6):q.append(G[20+i]-sum((q[j]*B[i-j]for j in range(i)),O))
 return r,G[18],[G[17],G[19],q[1]-B[1]*q[0]/2,q[5]]
def clear(f,r,m):
 # t^m f(-r/t). Polynomial arithmetic only.
 assert f.degrees()[-1]<=m
 rows=[{}for i in range(m+1)]
 for u,v in f.to_dict().items():
  rows[u[-1]][u[:-1]+(0,)]=int(v)
 return sum((R.from_dict(row)*t**(m-i)*(-r)**i for i,row in enumerate(rows)if row),O)
def verify(T,folder="cert_t170"):
 r,F18,Fs=raw(T)
 rho=r.subs({'t':0})
 P9=clear(F18,r,3)
 assert P9.degrees()[0]==9 and P9.coeffs()[0]==4
 M0=at0(F18)
 assert M0.degrees()[0]==3 and M0.coeffs()[0]==8 and at0(rho)
 u0=gg+at0(r.derivative(0))
 tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
 co=[{}for _ in range(36)]
 degree=None
 path=Path(folder)/f"fix170_{T}.cert"
 with path.open() as f:
  for line in f:
   k,n,j,A,B,D,H,v=map(int,line.split())
   if degree is None:degree=n
   assert k==B==0 and n==degree and 0<=j<36 and min(A,D,H)>=0 and 0<v<13
   assert A+4*D+5*H+(17,19,21,25)[j//9]+weights[j%9]<=n
   key=0,A,H,D,0
   assert key not in co[j]
   co[j][key]=v
 Vz=z**ztarget[T]*((z-1)if T==8 else I)
 total=-t**4*r*r*Vz
 total0=-gg**2*at0(Vz)
 for i,F in enumerate(Fs):
  polys=[R.from_dict(co[9*i+j])for j in range(9)]
  M=sum((b*c for b,c in zip(tb,polys)),O)
  total+=M*clear(F,r,4)
  total0+=(at0(polys[0])+at0(polys[7])*u0+at0(polys[8])*u0**2)*at0(F)
 assert not total%P9 and not (total0%M0)%at0(rho)
 print("T",T,"weight",degree,"terms",sum(map(len,co)),"both charts verified",flush=True)
def point_8_1():
 # For T=8, z=1, the extra certificate proves ge=0.
 r,F18,Fs=raw(8)
 r,F18,*Fs=[p.subs({'z':1})for p in (r,F18,*Fs)]
 rho=r.subs({'t':0});u0=gg+at0(r.derivative(0))
 P9=clear(F18,r,3)
 tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
 co=[{}for _ in range(36)]
 for line in Path('cert_t170/point8_1.cert').read_text().splitlines():
  i,n,j,D,H,v=map(int,line.split())
  assert i==4 and n==0 and j in range(36)
  assert min(D,H)>=0 and 0<v<13
  key=0,0,H,D,0
  assert key not in co[j]
  co[j][key]=v
 goal=g*L
 v=-clear(goal,r,6)
 v0=-at0(goal)
 for i,F in enumerate(Fs):
  A=[R.from_dict(co[9*i+j])for j in range(9)]
  v+=sum((u*w for u,w in zip(A,tb)),O)*clear(F,r,4)
  v0+=(at0(A[0])+at0(A[7])*u0+at0(A[8])*u0**2)*at0(F)
 assert not v%P9 and not (v0%at0(F18))%at0(rho)
 print("T=8 z=1 ge=0 verified, both t charts",flush=True)
if __name__=="__main__":
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 point_8_1()
 for T in map(int,sys.argv[1:]or ztarget):verify(T)

