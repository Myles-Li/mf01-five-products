"""First inner scale for the non-even double zero in (14,12)."""
from flint import ctx,nmod_mpoly_ctx
from pathlib import Path
import os,ctypes,sys
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
ctx.threads=1
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_gate.finite169 import det
from verify_ordinary27_zero import root,conv
R=nmod_mpoly_ctx.get(('a','b','d'),13);a,b,d=R.gens()
f=[1+a*0,a,b]+[d*(-1)**(i+1) for i in range(3,15)]
f[13]+=1;f[14]+=a
Y=root(f,14)
G=[conv(Y,Y,15+i) for i in range(10)]
B=root(Y,7)
L=[]
for i in range(4):L.append(G[3+i]-sum(L[k]*B[i-k]for k in range(i)))
j=[conv(B,B,i)-Y[i]for i in (8,9,10)]
e=[G[i+3]-conv(B,L,i)for i in (4,5,6)]
q=[conv(L,L,i)for i in range(3)]
D=det([j,e,q])
assert not G[1]%d
F=G[1]//d



from flint import nmod_poly
x=nmod_poly([0,1],13)
H=(a-1)**2-4*b
def reg(u,h):
 while not u%h:u=u//h
 return u
def bases():
 m,n,t=[reg(u,H)for u in [F.resultant(G[0],2),F.resultant(G[2],2),G[0].resultant(G[2],2)]]
 y=m.resultant(n,1).gcd(m.resultant(t,1))
 return [m,n,t],y
def atA(v):
 assert all(i+j==0 for _,i,j in v.to_dict())
 return sum(int(z)*x**i for (i,_,_),z in v.to_dict().items())
def trim(v):
 while v and not v[-1]:v.pop()
 return v
def monic(v,h):
 trim(v)
 if not v:return v
 w=v[-1].xgcd(h)[1]
 return [c*w%h for c in v]
def gcd0(v,w,h):
 while w:
  w=monic(w,h)
  while len(v)>=len(w):
   q=v[-1]
   for j in range(len(w)):v[j-len(w)]-=(w[j]*q)%h
   trim(v)
  v,w=w,v
 return monic(v,h)
def cols(f,h,B=None):
 v={}
 for (i,j,k),z in f.to_dict().items():
  n=k if B is not None else j
  assert not k or B is not None
  v[n]=v.get(n,0*x)+int(z)*x**i*(B.pow_mod(j,h) if B is not None else 1)
 return trim([v.get(m,0*x)%h for m in range(max(v.keys())+1)])
def gcdall(S,h,B=None):
 v=cols(S[0],h,B)
 for f in S[1:]:
  v=gcd0(v,cols(f,h,B),h)
 return v


def first():
 assert G[0].subs({'d':0})==8*(a**13*(a*a-4*b)-a*a-4*b)
 assert G[2].subs({'d':0})==6*(a*a-4*b)**2*(a-1)**13
 M,v=bases()
 deg=[]
 for h,k0 in atA(v).factor()[1]:
  n=h.degree();deg.append((n,k0))
  assert h.xgcd(h.derivative())[0]==1
  z=gcdall(M,h)
  if h==x-1:
   assert z==[0,0,1]
  elif h==x+1:
   assert z==[1,9,6,9,1]
  else:
   assert len(z)==2
   assert len(gcdall([F,G[0],G[2]],h,-z[0]))==2
   assert len(gcdall([F,G[0],G[2],G[3],G[4]],h,-z[0]))==1
   assert len(gcdall([F,G[0],G[2],D],h,-z[0]))==1
 m=[reg(u.compose(a,10*(a-1)**2,d),d+10*(a-1)**2)for u in [F,G[0],G[2]]]
 p=m[0].resultant(m[1],2).gcd(m[0].resultant(m[2],2))
 assert p==1
 print('ranked base degree',atA(v).degree(),'irreducible degrees and multiplicities',sorted(deg))
from flint import fmpq_poly,nmod_mat
from math import comb
def local():
 X=x;Z=X**7*(X+1)**6
 # exact rational square-root coefficients with B=1, C=t.
 t=fmpq_poly([0,1])
 g=root([t**0,t**0,t],14)
 for i in range(8,14):
  if i<13:assert int(g[i][0].p)%13==0 and int(g[i][0].p)%169
 H0=root([a**0,a,b],14)
 for p in [8,9]:
  vals=[]
  for i in [p,p+1]:
   w=g[i]//(4*t-1);assert not g[i]%(4*t-1)
   assert int(w(10).q)%13 and int(w(10).p)%13
  q0=H0[p].gcd(H0[p+1])
  assert q0==b**(p-7)*(a*a-4*b)
 assert not H0[13].subs({'b':0})-6*a**13
 for i in range(8,13):
  assert not H0[i]%(b**(i-7))
  assert not (H0[i]//b**(i-7)).subs({'b':0})==0
 E=(X+1)**12*X**14
 for c in [0,1]:
  S=Z*(X+c);p=9-c
  cols0=[S**2//(X+c)**i%S for i in [p,p+1,13]]+[(X**13-X**13*(X+1)**12)%S]
  assert cols0[-1]==X**13
  A=nmod_mat([[int(f0[j0])for f0 in cols0]for j0 in (13,12,11)],13)
  v,n=A.nullspace();assert n==1
  u=[int(v[i,0])for i in range(4)]
  assert u==([11,8,9,1]if not c else [3,9,7,1])
  w=sum(y*h for y,h in zip(cols0,u))
  assert w.degree()==10
  kd=root([int(S[14-i])*X**0 for i in range(15)],7)
  K=sum(k11[0]*X**(7-i) for i,k11 in enumerate(kd))
  L,E1=divmod(w,K)
  J=K*K-S
  if not c:
   assert not J and K==X**4*(X+1)**3
   J=K//X
  M=nmod_mat([[int(z0[i])for i in [6,5,4]]for z0 in [J,E1,L*L]],13)
  assert int(M.det())==(10 if not c else 3)
  print('inner residual c',c,'kernel',u,'F10',w[10],'moment determinant',M.det())
if __name__=='__main__':first();local()

