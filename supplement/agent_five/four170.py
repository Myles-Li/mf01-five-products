"""Score 170.  Two-coordinate projection, quartic-quotient gate; no residue-degree restriction.
Run in MF-01 using python -B agent_five/four170.py, tmp/deps on PYTHONPATH.
"""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.quad170 import independent
from verify_ordinary27_zero import data_gen,write13,wt
from verify_ordinary27_linear import degree
from itertools import combinations
from flint import nmod_mat,nmod_poly
if not __debug__:raise RuntimeError('enable assertions')
T,F,L,J,E,q,P=data_gen(3)
z,a,b,c,d,e,g=T.gens()
assert {**F,20:L[0]}==independent(T)
D=F[9]//g
A=F[9].derivative(5)
R=F[9]-A*e-D*g
Z=5*z**3+3*z*z*a
assert D==8*z**3+12*z*z*a+11*z*a*a+6*z*b+10*a**3+3*a*b+2*c
assert A.derivative(4)==2*z**0 and A.degrees()[-2:]==(0,0)
assert R.degrees()[-2:]==(0,0) and D.degrees()[-3:]==(0,0,0)

def fibers():
 # Slot order (z,a,tau,b,c,t,rho). t is the indeterminate for e.
 seq0=[z,a,c,d,0*z,e,g]
 DD=D.compose(*seq0)
 dd=-(A.compose(*seq0)+DD*b)/2
 seq=[z,a,c,d,dd,e,b*e+g]
 assert A.compose(*seq)+DD*b==0
 Y={i:r.compose(*seq)for i,r in F.items()}
 assert Y[9]==R.compose(*seq)+DD*g and not Y[9].degrees()[5]
 assert [Y[i].degrees()[5]for i in (17,18,19,21,25)]==[3,3,3,4,5]
 assert Y[21]//e**4==6*z+12*a+6*b and Y[25]//e**5==12*z**0
 def det(M):
  if len(M)==1:return M[0][0]
  return sum(((-1)**i*M[0][i]*det([r[:i]+r[i+1:]for r in M[1:]])for i in range(len(M))if M[0][i]),0*z)
 def minor(ff,ids):return det([[u//e**j%e for j in ids]for u in ff])
 L0=[Y[i]for i in (17,18,19)]
 few=[minor(pair,(j,3))for pair in combinations(L0,2)for j in (1,2)]
 few+=[minor([f,e*f,Y[21]],[2,3,4])for f in L0]
 few.append(minor([L0[0],e*L0[0],e**2*L0[0],Y[25]],[2,3,4,5]))
 weights=(1,1,1,2,3,5,6)
 assert [sum(i*j for i,j in zip(u.monoms()[0],weights))for u in few]==[15,10,16,11,17,12,15,17,19,21]
 assert all(not u.degrees()[5]for u in few)
 nz=[e-z*z*DD,Y[9]]+few
 zero=[r.subs({'g':0})for r in nz]+[g-z**5*b]
 return [(list(F.values())+[D],wt),(list(F.values())+[D+9*Z],wt),(nz,weights),(zero,weights)]

plans=[
 ('k3_4D',44,'123456','0605600','variable 6 unit at weight 6'),
 ('k3_4Z',44,'123456','0605600','variable 6 unit at weight 6'),
 ('k3_4few1',25,'112356','050','zero monomial exponents z,e,g 6 0 3'),
 ('k3_4few1tau',25,'112356','050','zero monomial exponents z,e,g 2 0 3')]
def verify(variant=None,select=None):
 for n,((forms,w),(tag,cap,weights,order,last))in enumerate(zip(fibers(),plans)):
  if select is not None and n!=select:continue
  p=here/(tag+'.txt')
  original=p.read_bytes()if p.is_file()else None
  write13(p,forms,w)
  if original is not None:assert p.read_bytes()==original
  log=here/(tag+str(cap)+(variant or '')+'.log')
  if variant is not None:
   cmd=['tmp/down'+variant+'13.exe',str(p),'6',str(cap),'1',weights,str(len(order)),'eg:'+order]
   out=subprocess.check_output(cmd,text=True,timeout=28)
   log.write_text(out,encoding='utf8')
  else:out=log.read_text(encoding='utf-8-sig')
  assert out.splitlines()[-1]==last
  print(tag,len(forms),'rows,',out.splitlines()[-1],flush=True)

def tops():
 # Translate e to u + (7z+9a)d, maintaining d,u weights 2,1.
 u=e+(7*z+9*a)*d
 M=(A*u+R)
 assert M.degrees()[4]<=1
 def subst(p,n):
  assert p.degrees()[-1]<=n
  q=p.compose(z,a,b,c,d,u,g)
  return sum((q//g**i%g)*D**(n-i)*(-M)**i for i in range(n+1))
 AA=subst(F[17],2)
 BB=subst(F[19]+(z+3*a)*F[18]/8,3)
 HH=subst(F[18],3)
 assert [degree(p)for p in (AA,BB,HH)]==[23,28,27]
 def top(p,n):
  w=lambda m:2*m[4]+m[5]
  assert max(w(m)for m in p.monoms())==n and p.degrees()[5]<=3
  q=T.from_dict({m:v for m,v in p.to_dict().items() if w(m)==n})
  return q.compose(z,a,b,c,z**0,-D*g/2,g)
 assert top(AA,7)==D**2*g*(D*g**2+6*D+6*Z)
 assert top(BB,8)==-D**3*(D+(10*g**2+9)*Z)
 assert top(HH,9)==D**3*g*(6+8*g**2)
 print("Three leading parts and weights agree")
 return AA,BB,HH

def specialized():
 # Evaluate coefficients at z=a=b=0,c=1 to recover the leading c-term.
 AA,BB,HH=tops()
 def coeffs(p):
  v=p.compose(0*z,0*z,0*z,z**0,d,e,g)
  out=[nmod_poly([],13)for _ in range(4)]
  for m,x in v.to_dict().items():
   assert not any(m[:4]) and m[6]==0
   out[3-m[5]][m[4]]=int(x)
  return out
 # Small determinant over F13[d], computed by polynomial addition/multiplication.
 from itertools import permutations
 def res(p,q):
  n=[0*p[0]]
  mat=[i*n+r+(2-i)*n for r in (p,q) for i in range(3)]
  total=0*p[0]
  for perm in permutations(range(6)):
   term=1+0*p[0]
   for i,j in enumerate(perm):term*=mat[i][j]
   if sum(l>r for i,l in enumerate(perm)for r in perm[i+1:])%2:total-=term
   else:total+=term
  return total
 u,v,w=map(coeffs,(AA,BB,HH))
 p0=res(u,v)
 q0=res(u,w)
 X=nmod_poly([0,1],13)
 assert p0==5*X**18+X**15+5*X**9+6*X**3
 assert q0==4*X**18+2*X**15+4*X**12+8*X**9+11*X**6+11*X**3+1
 # D=2, D^6=-1
 p=[int((-p0)[i])for i in reversed(range(19))]
 q=[int((-q0)[i])for i in reversed(range(20))]
 mat=[[0]*i+p+[0]*(18-i)for i in range(19)]+[[0]*i+q+[0]*(17-i)for i in range(18)]
 assert int(nmod_mat(mat,13).det())==1
 assert 19*90+18*87-4*18*19==3*636
 print("c^636 coefficient = 1")
if __name__=='__main__':
 verify('cross' if '--cross' in sys.argv else '' if '--rerun' in sys.argv else None,
        int(sys.argv[sys.argv.index('--select')+1])if '--select' in sys.argv else None)
 specialized()
