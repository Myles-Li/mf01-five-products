"""(12,14) coinciding endpoint values in F13, nonzero low constant v. 
Use the differential relation at gamma=0 and normalize by the leading G coefficient.
"""
from pathlib import Path
import sys,subprocess,os,ctypes
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import nmod_mpoly_ctx,ctx
from verify_ordinary27_zero import conv,prod,root,write13
ctx.threads=1
if not __debug__:raise RuntimeError("enable assertions")
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
def setup(which=4,loose=False):
 names={4:'abscrdvu',2:'arbfhvu',1:'adfhvu'}[which]
 w0={'a':1,'b':2,'c':3,'d':4,'f':5,'h':6,'s':2,'r':(3 if which==4 else 1),'v':7,'u':13}
 w=tuple(w0[k] for k in names)
 Q=nmod_mpoly_ctx.get(tuple(names),13)
 X=dict(zip(names,Q.gens()))
 a,v,u=X['a'],X['v'],X['u']
 o=a*0;I=a**0
 beta=a/4
 left=5-which
 p=I if which==4 else o
 s=X['s'] if which==4 else (I if which==2 else o)
 r=X.get('r',I)
 def part(h):
  B=root(h,6)
  L=[p,beta*p,s-(B[2]+B[1]*beta)*p]
  L.append(r-conv(B,L,3))
  Y=[o]+prod(B,L,3)
  def coeff(i):
   return sum(((7+2*i-3*k)*Y[k]*h[i-k]for k in range(1,min(i+1,len(Y)))),o)
  m=-coeff(5)/2
  E=m-conv(B,L,4)
  Y=[o]+prod(B,L+[E],5)
  assert not coeff(5)
  return coeff(6),coeff(7),Y,L,E
 h=[I]+[X.get(k,o)for k in 'abcdfh']
 for ind,k in enumerate([6-left,7-left]):
  assert not h[k]
  y=part(h)[ind];h[k]=I
  slope=part(h)[ind]-y
  assert slope and slope.is_constant(),slope
  h[k]=-y/int(slope.to_dict()[(0,)*len(names)])
 r1,r2,Y,L,E=part(h)
 assert not r1 and not r2
 W=prod(h,h,6)+[v]
 P=W+[o]*5+[-u*f for f in W]+[o]*12
 H=root(P,16); B=root(H,8)
 assert h==H[:7]
 G=[conv(H,H,i)-P[i] for i in range(33)]
 D=G[19+left]
 J=[conv(B,B,i)-H[i]for i in range(9,14)]
 j=[J[1],J[2],J[4]-beta*J[3]]
 C=[sum(((7+2*i-3*k)*Y[k]*H[i-k]for k in range(1,i+1)),o)for i in range(5)]
 Y+=[o]
 def diff(i):
  return -conv(H,C,i)-sum(((6+i-2*k)*W[k]*Y[i-k] for k in range(max(0,i-len(Y)+1),min(7,i)+1)),o)
 for i in range(8):assert not diff(i)
 for i in range(8,14):
  Y.append(diff(i)/(i-7))
  assert not diff(i)
 psi=-diff(14)/7
 F=[J[0],*G[17:20]]+[G[19+i]-D*Y[i]for i in range(1,7)if i!=left]
 F+=[diff(i)+(34-i)*W[i-14]*psi for i in range(15,21)]
 F+=[v*H[16]-D*C[4],v*G[26]-D*psi]
 F+=[(1 if i==0 else 2)*C[4]*H[16-i]-v*Y[13-i]-psi*W[6-i]for i in (0,1)]
 def wronsk(n):
  g=sum(((19+n-3*k)*H[k]*Y[n-k] for k in range(max(0,n-13),min(n,16)+1)),o)
  if 14<=n<=30:g-=psi*(33-2*(n-14))*H[n-14]
  if n<=4:g+=C[n]
  if 13<=n<=17:g-=u*C[n-13]
  if 26<=n<=30:g+=G[26]*C[n-26]
  return g
 for n in range(14):assert not wronsk(n),(n,wronsk(n))
 F+=[wronsk(n)for n in range(14,31)]
 # General homogeneous last projection
 T=[o]+prod(B,L+[E],12)
 def pi(X):
  return [X[7],X[8],X[10]-beta*X[9]]
 A=pi([x-y for x,y in zip(Y,T)])
 V=[I,W[1],W[3]-beta*W[2]]
 e=[v*x+psi*y for x,y in zip(A,V)]
 q0=prod(L,L,5)
 q=[q0[i]-q0[0]*B[i]for i in (2,3,4,5)]
 q=[q[0],q[1],q[3]-beta*q[2]]
 def det(x,y):return x[0]*y[1]-x[1]*y[0]
 delta=det(e,q)*j[2]-det(j,q)*e[2]+det(j,e)*q[2]

 if which==4:
  x,y=[A[i]-V[i]*A[0]for i in (1,2)]
  jj=[j[i]-V[i]*j[0]for i in (1,2)]
  hh=[q[i]-V[i]*q[0]for i in (1,2)]
  F+=[det(jj,hh)**2-4*det(jj,[x,y])*det([x,y],hh),delta,v*v*det(j,q)**2-4*det(j,e)*det(e,q)]


  if loose=='azero':F.append(a)

 elif which==2:
  assert not q[0] and not q[1]
  x,y=[A[i]-V[i]*A[0]for i in (1,2)]
  h1,h2=[j[i]-V[i]*j[0]for i in (1,2)]
  assert q[2]==2*r-5*a/4
  F+=[delta,q[2] if loose=='flat' else 4*x*x*h2-4*x*y*h1+q[2]*h1*h1]
 # Check both differential rows in ascending powers of x.  Here `real` represents
 # the Laurent summand x^{-1}*(-psi) together with the polynomial Y.
 def deriv(f):return [i*f[i]for i in range(1,len(f))]
 def times(f,g):return [conv(f,g,k)for k in range(len(f)+len(g)-1)]
 def sub(f,g):return [(f[i]if i<len(f)else o)-(g[i]if i<len(g)else o)for i in range(max(len(f),len(g)))]
 def mscale(k,f):return [k*y for y in f]
 def plus(f,g):return sub(f,mscale(-1,g))
 ax=W[::-1];sx=H[::-1];cx=C[::-1]
 real=[-psi]+list(reversed(Y))
 # x*S*C - A*(x*real') + x*A'*real; real/x represents G/D modulo ell*A/x
 one=plus(sub([o]+times(sx,cx),[o]+times(ax,deriv(real))),[o]+times(deriv(ax),real))
 assert not one[0]
 for n in range(21):
  g=diff(n)+((34-n)*W[n-14]*psi if n>=14 else o)
  assert one[21-n]==-g,(n,len(one),len(one[21-n]+g))
 # x^2(2 Q S' - Q' S) + x^13 (x^13-u) C; use ell*D=G26
 two=plus(sub(times(real,[sx[0]]+[sx[l]*(1+2*l)for l in range(1,17)]),
              [o]+times(deriv(real),sx)),mscale(G[26],cx))
 two=plus(two,sub([o]*26+cx,mscale(u,[o]*13+cx)))
 assert [wronsk(n)for n in range(31)]==two[::-1]
 assert [l for l in Y[1:7]]==prod(B,L+[E],5)
 assert T[1:7]==Y[1:7]
 F=[f for f in F if f]
 for f in F:
  assert len(set(sum(i*j for i,j in zip(w,m))for m in f.monoms()))==1
 return Q,w,F,D




def run(i,D,order,extra='',binary='tmp/qproof168.exe'):
 Q,w,F,M=setup(i,extra)
 tag='agent_cross/u168_'+str(i)+extra+'.txt'
 write13(tag,[f for f in F if sum(x*y for x,y in zip(f.monoms()[0],w))<=D],w)
 token=''.join(str(k)if k!=13 else 'd'for k in w[1:])
 cmd=[binary,tag,str(len(w)-1),str(D),'1',token,str(len(order)),'uv:'+order]
 print(' '.join(cmd),flush=True)
 p=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
 q=''
 for z in p.stdout:
  if z.startswith(b'derived '):continue
  q=z.decode(errors='replace').strip()
  if q.startswith(('pass','unit','variable','weight',str(D)+' ','32 ','36 ','Assertion')):print(q,flush=True)
 assert not p.wait()
 return q



if __name__=='__main__':
 for i,D,order,opt,result in (
  (1,37,'45','',(5,13)),
  (2,33,'56','flat',(6,26)),
  (2,33,'565','',(5,28)),
  (4,47,'76','azero',(6,14))):
  assert run(i,D,order,opt)=='variable %d unit at weight %d'%result
