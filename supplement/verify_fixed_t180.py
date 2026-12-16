"""Direct certificate checks for the exceptional T values of score 180.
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
ztarget={0:(19,-1,0),2:(19,-1,0),4:(16,-1,0),6:(16,-1,0),8:(16,-1,0),10:(23,-1,0),11:(16,8,1),12:(16,-1,0)}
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
 if T is None:
  z=I
  a=2*I;b=R.gens()[1]+3
 else:
  z=R.gens()[1]
  a=1+2*z;b=T+3*z*z
 c=t-(5*z**3+7*z*z*a+12*z*a*a+3*z*b+10*a**3+3*a*b)/2
 Y=[comb(15,i)*(-z)**i for i in range(16)]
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
def verify(T,folder="cert_t180"):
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
 path=Path(folder)/f"fix180_{T}.cert"
 with path.open() as f:
  for line in f:
   k,n,j,A,B,D,H,v=map(int,line.split())
   if degree is None:degree=n
   assert k==B==0 and n==degree and 0<=j<36 and min(A,D,H)>=0 and 0<v<13
   assert A+4*D+5*H+(17,19,21,25)[j//9]+weights[j%9]<=n
   key=0,A,H,D,0
   assert key not in co[j]
   co[j][key]=v
 s,a,j=ztarget[T]
 Vz=z**s*(z-a)**j
 total=-t**4*r*r*Vz
 total0=-gg**2*at0(Vz)
 for i,F in enumerate(Fs):
  polys=[R.from_dict(co[9*i+j])for j in range(9)]
  M=sum((b*c for b,c in zip(tb,polys)),O)
  total+=M*clear(F,r,4)
  total0+=(at0(polys[0])+at0(polys[7])*u0+at0(polys[8])*u0**2)*at0(F)
 assert not total%P9 and not (total0%M0)%at0(rho)
 print("T",T,"weight",degree,"terms",sum(map(len,co)),"both charts verified",flush=True)
def zero_chart():
 # Here the second ring variable is beta=b-3 at z=1, p=0.
 r,F18,Fs=raw(None)
 rho=r.subs({'t':0})
 P9=clear(F18,r,3)
 M0=at0(F18)
 assert P9.degrees()[0]==9 and P9.coeffs()[0]==4
 assert M0.degrees()[0]==3 and M0.coeffs()[0]==8 and at0(rho)
 u0=gg+at0(r.derivative(0))
 tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
 co=[{}for _ in range(36)]
 degree=None
 with Path("cert_t180/p0_180.cert").open()as f:
  for line in f:
   k,n,j,A,B,D,H,v=map(int,line.split())
   if degree is None:degree=n
   assert A==0 and k==5 and n==degree and 0<=j<36 and min(B,D,H)>=0 and 0<v<13
   assert 2*B+4*D+5*H+(17,19,21,25)[j//9]+weights[j%9]<=n
   key=0,B,H,D,0
   assert key not in co[j]
   co[j][key]=v
 total=-t**4*r*r
 total0=-gg**2
 for i,F in enumerate(Fs):
  polys=[R.from_dict(co[9*i+j])for j in range(9)]
  M=sum((b*c for b,c in zip(tb,polys)),O)
  total+=M*clear(F,r,4)
  total0+=(at0(polys[0])+at0(polys[7])*u0+at0(polys[8])*u0**2)*at0(F)
 assert not total%P9 and not (total0%M0)%at0(rho)
 print('p=0 z=1','weight',degree,'terms',sum(map(len,co)),'both charts verified',flush=True)
def point_11_8():
 T=11
 def spec(p):return p.subs({'z':8})
 a=1+2*z;b=T+3*z*z
 c=t-(5*z**3+7*z*z*a+12*z*a*a+3*z*b+10*a**3+3*a*b)/2
 r,F18,Fs=raw(T)
 r,F18,Fs=spec(r),spec(F18),list(map(spec,Fs))
 rho=r.subs({'t':0})
 u0=gg+at0(r.derivative(0))
 P9=clear(F18,r,3)
 tb=[t**(j+2)for j in range(7)]+[-rho*t,rho*rho]
 goals=[O,O,spec(c),d,L,g]
 constants=[0,0,10,1,9,11]
 co=[[{} for _ in range(36)] for _ in goals]
 for line in Path("cert_t180/point11_8.cert").read_text().splitlines():
  i,n,j,D,H,v=map(int,line.split())
  assert i in range(2,6) and n==constants[i] and j in range(36)
  assert min(D,H)>=0 and 0<v<13
  co[i][j][(0,0,H,D,0)]=v
 for k in range(2,6):
  goal=g*(goals[k]-constants[k])
  v=-clear(goal,r,6)
  v0=-at0(goal)
  for i,F in enumerate(Fs):
   A=[R.from_dict(co[k][9*i+j])for j in range(9)]
   v+=sum((u*w for u,w in zip(A,tb)),O)*clear(F,r,4)
   v0+=(at0(A[0])+at0(A[7])*u0+at0(A[8])*u0**2)*at0(F)
  assert not v%P9 and not (v0%at0(F18))%at0(rho)
 # Convert to z=1. Compute the determinant from the polynomial again.
 pt=[int(spec(a).coeffs()[0]),int(spec(b).coeffs()[0]),*constants[2:]]
 pt=[u*pow(8,-i,13)%13 for i,u in enumerate(pt,1)]
 assert pt==[7,5,2,1,6,2]
 P=mul([comb(15,i)*(-1)**i*I for i in range(16)],[I]+[u*I for u in pt[:5]],32)
 P[6]+=pt[-1];P[19]-=2*pt[-1]
 S=sqrt(P,16);B=sqrt(S,8)
 G=[u-v for u,v in zip(mul(S,S,32),P)]
 J=[u-v for u,v in zip(mul(B,B,16),S)]
 assert not any(G[:20]+J[:10])
 A=[]
 for i in range(4):A.append(G[20+i]-sum((A[j]*B[i-j]for j in range(i)),O))
 E=[u-v for u,v in zip(G[20:],mul(B,A,12))]
 def proj(C):
  U=[v-C[0]*w for v,w in zip(C,B)]
  return (U[2],U[3],U[5]-7*B[1]*U[4])
 U,V0,Y=proj(J[8:]),proj(E[4:]),proj(mul(A,A,5))
 D=-16*sum((U[i]*(V0[i-2]*Y[i-1]-V0[i-1]*Y[i-2])for i in range(3)),O)
 assert D==11
 print("T=11 z=8 all coordinates verified. Scaled determinant 11",flush=True)
if __name__=="__main__":
 if os.name=="nt":
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 zero_chart()
 point_11_8()
 for T in map(int,sys.argv[1:]or ztarget):verify(T)

