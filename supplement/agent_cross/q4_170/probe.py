"""Small tests of the translated section in score 170, characteristic 13."""
from pathlib import Path
import sys,os,ctypes,subprocess
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent))
from audit_d3 import moments,write13,conv,prod,degree
from flint import nmod_mpoly_ctx,ctx
ctx.threads=1
(T,rows,h,C,W5,cols,F,L,J,E,q,P),_=moments(3)
z,a,b,c,d,e,g=T.gens()
one=z**0;nil=0*z
def square(kappa,nu):
 A=(kappa+1)*7%13;B=7*(nu-A*A+2*A)%13
 # Q=(x-1)(x^2+A x+B)^2
 return int(F[9](1,kappa,nu,2*A*B-A*A-2*B,B*B-2*A*B,-B*B,0))
def profile(kappa,nu,mode,dmax,center=1):
 # p=a-kappa z, q=b-nu z^2. Choose p=q=0, or q=p^2 and d=p^4.
 if mode=='origin':
  U=nmod_mpoly_ctx.get(tuple('zcdeg'),13)
  z,c,d,e,g=U.gens();p=0*z;q=0*z;wt=(1,3,4,5,6)
 elif mode=='slice':
  U=nmod_mpoly_ctx.get(tuple('zpceg'),13)
  z,p,c,e,g=U.gens();q=center*p*p;d=p**4;wt=(1,1,3,5,6)
 elif mode=='rank':
  U=nmod_mpoly_ctx.get(tuple('zpcdeg'),13)
  z,p,c,d,e,g=U.gens();q=center*p*p;wt=(1,1,3,4,5,6)
 else:raise ValueError(mode)
 v=[x.compose(z,p+kappa*z,q+nu*z*z,c,d,e,g)for x in F.values()]
 name=base/f'probe_{kappa}_{nu}_{mode}_{center}'
 write13(name.with_suffix('.txt'),v,wt)
 out=subprocess.check_output(['tmp/frobrank.exe',str(name.with_suffix('.txt')),str(len(wt)-1),str(dmax),'1',''.join(map(str,wt[1:]))],text=True,timeout=20)
 name.with_suffix('.log').write_text(out)
 vals={int(t.split()[0]):int(t.split()[2])for t in out.splitlines()if 'dim_bound'in t}
 assert len(vals)==dmax+1
 return [vals[j]for j in range(dmax+1)]
if __name__=='__main__':
 print('F9/g derivative',F[9].derivative(6),flush=True)
 for k in range(13):
  if k in [2,10]:continue
  print('k',k,'square',square(k,0),'double',k*k%13,'pT=1 exceptional a=2',((2-k)**2-8)%13,'a=10',((10-k)**2-10)%13,flush=True)
 for arg in sys.argv[1:]:
  k,nu,s,d0=arg.split(',')
  v=profile(int(k),int(nu),s,int(d0))
  print(arg,'sum',sum(v),'tail',v[-12:])

