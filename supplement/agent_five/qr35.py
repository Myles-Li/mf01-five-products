"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.cut170 import *
from agent_five.module170 import M5,wmax,top,take,Z0
S2=[x*M[4] for x in U];S2[3]=-conv(M,U,7)
F2=[M[4]*z**11*2*(3-i)*h[i]+conv(Z,S2,i)for i in range(7)]
X35=conv(V,F2,20)
E=e+(e-M5)/11
def origin(P):return P.compose(z,a,b,c,d,E,g)
Y35=origin(X35)

from agent_five.base170 import rows
p9,p17,p18,p19,p20,p21,pps,p25,Bb,th=[p for r,p in rows()]
u=take(p9,0,1)
z9=(d*p17-9*d**3*p9)/6
v5=(d*d*g*p9-u*p20/9)/9
sig=u+9*Z0
s5=-(d*p19+sig*4*p20/9)/11
z5=(s5-v5)/9
def lowerX(p):
 for j in range(p.degrees()[6],2,-1):
  p-=g**(j-3)*(p//g**j%g)*p18/8
 q=p//g**2
 if q.degrees()[4]>=2:p-=(q//d**2)*p20/9
 # p20 also has g^3 term; remove again
 if p.degrees()[6]>=3:p-=(p//g**3)*p18/8
 return p
r1=lowerX(Y35)
q1=take(r1,7,1)
assert q1*z*z==9*Z0
r2=lowerX(z*z*r1-9*d**4*z9)

def normalE(p):
 for i in range(4,-1,-1):
  if p.degrees()[6]>=i+3:p-=(p//g**(i+3))*g**i*p18/8
 while True:
  terms=[(2*r+3*t,t,r) for r,t in set((v[4],v[6])for v in p.monoms())if t>=3 or t==2 and r>=2]
  if not terms:return p
  _,j,i=max(terms)
  if j>=3:p-=take(p,i,j)*d**i*g**(j-3)*p18/8
  else:p-=take(p,i,j)*d**(i-2)*p20/9
def removeZ(p,w):
 assert wmax(p)==w
 j=w%2;i=(w-3*j)//2
 q=take(p,i,j)
 return normalE(Z0*p-q*(d**(i-3)*z9 if j else d**(i-5)*z5))
r3=removeZ(r2,16)
r4=removeZ(r3,15)
r5=removeZ(r4,14)
from agent_five.base170 import terms
from flint import nmod_mat
eq=rows()+[(23,12*c**6*e+8*c**5*d**2+3*c*e**4),(24,11*c**8+10*c**3*e**3+5*d*e**4),(25,c**5*e**2+e**5)]
def getB():
 ms=terms(13)
 terms0=[]
 for (n,p),ma in zip(eq,[3,7,9,8,10,9,9,11,8,10,10,11,11]):
  ph=p.compose(nil,nil,nil,c,d,e,g)
  for i,j in terms(13-ma):
   terms0.append((n+4*i+6*j,[(m[3],m[4],m[5],m[6],int(x))for m,x in (ph*d**i*g**j).to_dict().items()]))
 out=[]
 for n in range(27):
  cols=sorted([(k,i,(n-4*i-6*j-3*k)//5,j) for i,j in ms for k in range((n-4*i-6*j)//3+1)if (n-4*i-6*j-3*k)%5==0],key=lambda m:(m[3],m[1],m[2],m[0]),reverse=True)
  lines=[(k,(n-r-3*k)//5,row)for r,row in terms0 for k in range((n-r)//3+1)if (n-r-3*k)%5==0]
  A=nmod_mat(len(lines),len(cols),13)
  for i,(u,v,row)in enumerate(lines):
   for k,r,l,j,x in row:A[i,cols.index((k+u,r,l+v,j))]=x
  B,rank=A.rref()
  piv=[next(j for j in range(len(cols))if B[i,j])for i in range(rank)]
  out.extend(m for j,m in enumerate(cols)if j not in piv)
 return out
bv=getB()

import struct
from pathlib import Path
fn=here/'qr81_matrix.bin'
def coeffs():
 with fn.open('rb')as f:
  wt=list(f.read(81));rt=list(f.read(41))
  assert wt==[3*k+4*i+5*l+6*j for k,i,l,j in bv]
  for s in [3,5]:
   bb=f.read(struct.unpack('<i',f.read(4))[0])
   out=[{} for m in bv]
   for i,j,u,v,w,x in struct.iter_unpack('6B',bb):
    assert wt[i]-wt[j]+s==u+v+2*w
    out[i].setdefault(j,{})[(u,v,w,0,0,0,0)]=x
   for i,row in enumerate(out):
    for j in row:row[j]=T.from_dict(row[j])
   yield out
CT,MT=coeffs()
def mul(row,A):
 out={}
 for i,x in row.items():
  if not x:continue
  for j,p in A[i].items():out[j]=out.get(j,nil)+x*p
 return {j:x for j,x in out.items()if x}
def add(a,b):
 for i,v in b.items():a[i]=a.get(i,nil)+v
 return a
def compact(p):
 flat={}
 for m,x in p.to_dict().items():
  k,i,l,j=m[3:]
  t=bv.index((0,i,0,j))
  flat.setdefault((k,l),{}).setdefault(t,{})[m[:3]+(0,0,0,0)]=x
 row={}
 for l in reversed(range(max(l for k,l in flat)+1)):
  r={}
  for k in reversed(range(max((k for k,v in flat if v==l),default=-1)+1)):
   r=add(mul(r,CT),{i:T.from_dict(v)for i,v in flat.get((k,l),{}).items()})
  row=add(mul(row,MT),r)
 return row
V46=compact(r5)

def table():
 bs=[]
 for w,row in [(46,V46),(49,mul(V46,CT)),(51,mul(V46,MT))]:
  f=bytearray()
  for j,p in row.items():
   for m,x in p.to_dict().items():
    k,i,l,v=bv[j]
    assert w==3*k+4*i+5*l+6*v+m[0]+m[1]+2*m[2] and not any(m[3:])
    f.extend((len(bs),j,m[0],m[1],m[2],int(x)))
  bs.append(f)
 return b''.join(bs)

def deep(x):return x.compose(one,-2*a,a*a,nil,nil,nil,nil)
def sx(x):return sq(x).compose(nil,a,(b+3*a*a-2*a+1)/2,nil,nil,nil,nil)
def proof():
 assert degree(X35)==35
 assert not conv(M,S2,7)
 assert all(v==0 for v in [M[4]*z**11*2*(3-i)*h[i]+conv(Z,S2,i)for i in range(7,11)])
 # Determinantal dependence of the two reconstructions
 # chi: delta U3 = -[K U]_7 ; X35: M4 U3 = -[M U]_7.
 assert M[4]*chi-delta*X35==psi*conv(V,Z,17)
 assert deep(X35)==2*a**7*(a-1)**8
 assert deep(X35).gcd(deep(psi))==1
 assert sq(X35)==12*(a*a+10*a*b+3*a+7*b*b+2*b)*(a*a+9*b)**4*b**5
 s1,s2,s3=map(sq,[F[9],psi,X35])
 assert s1.resultant(s2,2).gcd(s1.resultant(s3,2))==1
 for row in list(F.values())[1:]+[L[0]]:
  assert not sq(row) and not deep(row)
 assert not deep(F[9])
 f,p=map(sx,[F[9],psi])
 assert f//a**9==5 and p//a**8==8
 ds=f.resultant(p,1)
 dd=deep(psi).resultant(b+3*a*a,1)
 assert ds.gcd(dd)==1 and ds.gcd(f.resultant(sx(Z0),1))==1 and deep(Z0).gcd(deep(psi))==1
 D=ds*dd
 assert D.degrees()[2]==41 and D.gcd(D.derivative(2))==1
 factors=sorted((q.degrees()[2],k)for q,k in D.factor()[1])
 assert factors==[(1,1),(1,1),(2,1),(4,1),(33,1)]
 assert [i for i in range(13)if not D(0,0,i,0,0,0,0)]==[4,7]
 print('square and deep families, factors of D:',factors)
 print('Ds =',ds,'\nDd =',dd)
 assert wmax(r5)==13 and len(r5)==48148 and sum(len(x)for x in V46.values())==19399
 # Direct check in K[A] or K[A,B] that the compressed expression cuts
 # each family at the level of the uncompressed auxiliary reduction.
 for f0,mapper in [(deep(psi),deep),(s1,sq)]:
  tmp=r5.compose(z,a,b,c,d,M5,g)-z*z*Z0**3*X35
  if mapper==deep:
   assert mapper(tmp)%f0==0
  else:
   # The high X9 row may contribute; avoid computing the entire ideal here.
   assert not mapper(tmp)%s1
 print('V46 supported on',len(V46),'columns; W has',len(X35),'terms.')
def export():
 b=here/'qr81_basis.txt'
 record=''.join(' '.join(map(str,m))+'\n' for m in bv)
 if b.exists():assert b.read_text(encoding='ascii')==record
 else:b.write_text(record,encoding='ascii')
 out=here/'qr35.bin'
 s=table()
 if out.exists():assert out.read_bytes()==s
 else:out.write_bytes(s)

if __name__=='__main__':
 proof()
 export()

