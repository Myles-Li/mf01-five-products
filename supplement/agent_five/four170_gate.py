"""Two projected conics for quartic quotients at (10,17), and nonzero leading terms."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_zero import data_gen,write13,wt,conv,prod,root
from verify_ordinary27_linear import degree
from math import comb
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError('enable assertions')

def pencil():
 T,X,L,j,eta,q,P=data_gen(3)
 z,a,b,c,d,e,g=T.gens()
 one=z**0;nil=0*z
 W=P[:10]
 H=root(P,16)
 C=root(H,8)
 V=prod(prod(C,C,7),C,7)
 M=[one,-3*z,3*z*z,-z**3]
 for _ in range(5):M=prod(M,W,10)
 I=[nil]+[V[i]/(i+1) for i in range(7)]
 K=prod(I,M,7)
 delta=K[4]
 assert delta==7*z**3+9*z*z*a+7*z*a*a+2*z*b+2*a**3+5*a*b+6*c
 cb=C[1]/2
 p=(C[2]-cb*cb)/2
 b0=(C[3]-2*cb*p)/2
 m=W[3]-cb*W[2]
 rb=C[5]-cb*C[4]
 j2=j[1]-W[1]*j[0]
 j3=j[2]-m*j[0]
 def formulas(r):
  U=[nil,6*r,(W[1]+5*z)*r,nil]
  for n in range(4,11):
   U.append(sum((2*(3-i)*H[i]*comb(i-n-1,2)*z**(11+n-i) for i in range(n+3,16)),nil))
  S=[delta*u for u in U]
  S[3]=-conv(K,U,7)
  assert not conv(K,S,7)
  y=[conv(M,S,i)/(7-i) if i!=7 else nil for i in range(11)]
  Y=prod(W,y,10)
  qs=[]
  for i in range(7):qs.append(Y[i]-conv(C,qs,i))
  assert qs[0]==0 and qs[1]==delta*r and qs[2]==cb*delta*r and qs[6]==0
  A,B=qs[3],qs[4]
  rr=[Y[i]-conv(C,qs,i)for i in range(11)]
  assert not any(rr[:7])
  C0=rr[8]-W[1]*rr[7]
  D0=rr[10]-cb*rr[9]-m*rr[7]
  alpha=A-p*delta*r
  beta=B-b0*delta*r+cb*alpha
  DD=beta-W[1]*alpha
  ZZ=-cb**2*B-delta*r*rb/2-m*alpha
  return (A,B,C0,D0,DD,ZZ,2*B-cb*A,alpha)
 f0=formulas(nil)
 f1=[a1-a0 for a1,a0 in zip(formulas(one),f0)]
 assert [x+2*y for x,y in zip(f0,f1)]==list(formulas(2*one))
 assert [degree(r)for r in f0]==[17,18,22,24,18,20,18,17]
 assert [degree(r)for r in f1]==[5,6,10,12,6,8,6,5]
 A1,B1,C1,D1,H1,Z1,K1,Y1=f1
 N=2*delta*Z1+A1*K1
 assert degree(N)==11
 return list(X.values()),f0,f1,delta,j2,j3,H1,N

def gate_audit():
 # Compare the two conics and the first row with the three original equations
 # without dividing by a component of j, eta or q.
 T=nmod_mpoly_ctx.get(('delta','zeta','r','t','cb','p','b0','m','rb','W1',
                       'A','B','j1','j2','j3','u1','u2','u3'),13)
 D,v,r,t,c,p,b,m,rb,W1,A,B,j1,j2,j3,u1,u2,u3=T.gens()
 # The actual coefficients of L,eta are zeta/delta times
 # (delta*r, c*delta*r,A,B) and (u1,u2,u3), respectively.
 R=D*r
 L=[R,c*R,A,B]
 # C1=2c, C2=2p+c^2, C3=2b+2cp.
 q1=conv(L,L,2)-R*R*(2*p+c*c)
 q2=conv(L,L,3)-R*R*(2*b+2*c*p)
 q3=conv(L,L,5)-c*conv(L,L,4)-R*R*rb
 Y=A-p*R
 H=B-b*R+(c-W1)*Y
 Z=-c*c*B-R*rb/2-m*Y
 F0=[4*D**2*t*t*j-4*D*t*u+q for j,u,q in zip((j1,j2,j3),(u1,u2,u3),(q1,q2,q3))]
 assert F0[0]==2*D*(2*D*t*t*j1-2*t*u1+r*Y)
 assert F0[1]-W1*F0[0]==2*D*(2*D*t*t*(j2-W1*j1)-2*t*(u2-W1*u1)+r*H)
 assert F0[2]-m*F0[0]==4*D**2*t*t*(j3-m*j1)-4*D*t*(u3-m*u1)+A*(2*B-c*A)+2*D*r*Z
 print("Three rows agree identically before and after projection.")

def checks(variant=None):
 X,f0,f1,delta,j2,j3,H1,N=pencil()
 for name,cap,extra,last in [('lead',36,[H1,N],'variable 6 unit at weight 6'),
                              ('pivot',34,[H1,f1[2],j2],'unit at weight 31')]:
  tag='k3_4'+name
  p=here/(tag+'.txt')
  original=p.read_bytes()if p.is_file()else None
  write13(p,X+extra,wt)
  if original is not None:assert p.read_bytes()==original
  log=here/(tag+str(cap)+(variant or '')+'.log')
  if variant is not None:
   cmd=['tmp/down'+variant+'13.exe',str(p),'6',str(cap),'1','123456','7','eg:0605600']
   out=subprocess.check_output(cmd,text=True,timeout=26)
   log.write_text(out,encoding='utf8')
  else:out=log.read_text(encoding='utf-8-sig')
  assert out.splitlines()[-1]==last
  print(name,out.splitlines()[-1],flush=True)
if __name__=='__main__':
 gate_audit()
 checks('cross' if '--cross' in sys.argv else '' if '--rerun' in sys.argv else None)

