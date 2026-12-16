"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.module170 import *
from agent_five.base170 import terms
def key(m):
 return (3*m[3]+4*m[4]+6*m[6],m[6],m[4])
def lead(p):
 t=max(p.monoms(),key=key);k=key(t)
 cf={m[:3]+(0,0,m[5],0):v for m,v in p.to_dict().items() if key(m)==k}
 return t[3],t[4],t[6],T.from_dict(cf)
def normalize(rows):
 piv={}
 for r,p in rows:
  while p:
   k,i,j,cf=lead(p)
   if (i,j) not in piv:
    assert cf.is_constant(),(r,i,j,k,cf)
    piv[i,j]=(k,p/cf)
    break
   h,q=piv[i,j]
   if k<h:
    assert cf.is_constant()
    piv[i,j]=(k,p/cf);k,p,cf,h,q=h,q,one,k,p/cf
   p-=q*cf*c**(k-h)
  assert p
 return piv
small=[(9+4*i+6*j,P9*d**i*g**j)for i,j in terms(7)]+[(17,P17),(18,P18),(19,P19),(20,P20),(21,d*P17),(25,d*B8)]
small=sorted(small,key=lambda x:x[0])
piv=normalize(small)

mon=[(k,i,j)for(i,j),(v,q)in sorted(piv.items())for k in range(v)]
assert len(mon)==28
def pieces(p):
 q={}
 for m,cf in p.to_dict().items():
  q.setdefault((m[3],m[4],m[6]),{})[m[:3]+(0,0,m[5],0)]=cf
 return {mk:T.from_dict(coeff)for mk,coeff in q.items()}
def tag(t):
 k,i,j=t
 return (3*k+4*i+6*j,j,i)
table={}
for (i,j),(h,q) in piv.items():
 s=pieces(q)
 assert s.pop((h,i,j))==1
 assert all(tag(t)<tag((h,i,j))for t in s)
 table[i,j]=(h,s)
def red(p):
 vals=pieces(p)
 while True:
  big=max((t for t in vals if t[0]>=table[t[1:]][0]),key=tag,default=None)
  if big is None:break
  k,i,j=big
  lead=vals.pop(big)
  h,q=table[i,j]
  for (l,u,v),r in q.items():
   t=(l+k-h,u,v)
   vals[t]=vals.get(t,nil)-lead*r
 return [vals.get(t,nil)for t in mon]
def mw(m):return 3*m[0]+4*m[1]+6*m[2]
Cmat=[red(c**(k+1)*d**i*g**j)for k,i,j in mon]
R0=[red(p)for p in [P21,Ppsi,g*P17,d*P19,theta]]
def mulC(row):
 return [sum((x*y for x,y in zip(row,col)if x and y),nil)for col in zip(*Cmat)]

# R0[0],R0[1],R0[2],R0[4] have four uniform pivots on the genuine open chart.
from flint import nmod_mat
Z1=z+11*a
omega=z**3+11*z*z*a+5*z*a*a+10*z*b+6*a**3+9*a*b
gamma=z*b+4*a**3+6*a*b
target=list(map(mon.index,[(2,3,0),(0,3,1),(0,5,0),(6,1,0)]))
free=[i for i in range(28)if i not in target]
t,u,h,k=target
R=[R0[i]for i in [0,1,2,4]]
assert all(R[i][k]==0 for i in range(3)) and all(R[i][h]==0 for i in range(2))
assert R[0][t]*R[1][u]-R[0][u]*R[1][t]==10*Z1*gamma*z*z
assert R[2][h]==10*z*z*Z1 and R[3][k]==12*omega
assert not any(x+(U-2*c)*y/2 for x,y in zip(mulC(R[2]),R[2]))
for idx,rs in enumerate([Cmat,R0]):
 for r,n in zip(rs,([mw(m)+3 for m in mon],[21,21,23,23,25])[idx]):
  for q,h0 in zip(r,mon):
   for m in q.monoms():
    diff=n-mw(h0)-sum(i*j for i,j in zip(m,wt))
    assert diff>=0 and diff%5==0 and not any(m[3:])

def units(rerun=None):
 for i,p in enumerate([Z1,omega,gamma]):
  src=here/('qr_unit'+str(i)+'.txt')
  old=src.read_bytes()
  write13(src,list(F.values())+[L[0],p],wt)
  assert old==src.read_bytes()
  log=here/('qr_'+('cross' if rerun=='cross' else 'unit')+str(i)+'.log')
  if rerun is not None:
   data=subprocess.check_output(['tmp/down'+rerun+'13.exe',str(src),'6',str([37,38,38][i]),
         '1','123456','7','eg:0605600'],text=True,timeout=26)
   log.write_text(data,encoding='ascii')
  else:data=log.read_text(encoding='ascii')
  assert data.splitlines()[-1]=='unit at weight '+str([35,36,36][i])
  print(i,data.splitlines()[-1])

def ev(A,pt):
 return nmod_mat([[int(x(*pt,0,0,0,0)) for x in row] for row in A],13)

def compress(pt):
 # Prime field example; all formulas use ordinary matrix operations over the chosen field.
 def submat(B,rows,cols):
  return nmod_mat([[B[i,j]for j in cols]for i in rows],13)
 if not pt[0] or any(not p(*pt,0,0,0,0) for p in (Z1,omega,gamma)):return None
 C=ev(Cmat,pt)
 A=ev(R,pt)
 W=-submat(A,range(4),target).inv()*submat(A,range(4),free)
 E=nmod_mat(28,24,13)
 for j,i in enumerate(free):E[i,j]=1
 for j,i in enumerate(target):
  for l in range(24):E[i,l]=W[j,l]
 assert not any((A*E).entries())
 B=submat(C,free,range(28))*E
 J=nmod_mat((ev([R0[3]],pt)*E).tolist()+(A*C*E).tolist(),13)
 return B,J

if __name__=='__main__':
 units('cross' if '--cross' in sys.argv else '' if '--rerun' in sys.argv else None)
 print('Column profile',[(i,j,h)for (i,j),(h,q)in sorted(piv.items())])
 print('Term counts for C and R:',[sum(len(x)for row in q for x in row)for q in [Cmat,R0]])
 for pt in [(1,2,3),(1,1,1),(1,0,0)]:
  v=compress(pt)
  if v is None:continue
  B,J=v
  tbl=[]
  for _ in range(24):
   tbl.extend(J.tolist())
   if nmod_mat(tbl,13).rank()==24:break
   J=J*B
  print(pt,'Krylov rank',nmod_mat(tbl,13).rank())

