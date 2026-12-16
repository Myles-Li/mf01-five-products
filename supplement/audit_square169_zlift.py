"""Check lifted branches from scratch, using only Python integer arithmetic.
Use rho throughout; do not suppress odd powers. Verify ideal containment by two lengths.
"""
import json
from pathlib import Path
from fractions import Fraction
from math import comb
if not __debug__:raise RuntimeError('enable assertions')

L=44
P=13**13
O=(0,0);I=(1,0)
def plus(x,y):return ((x[0]+y[0])%P,(x[1]+y[1])%P)
def sub(x,y):return ((x[0]-y[0])%P,(x[1]-y[1])%P)
def mul(x,y):return ((x[0]*y[0]+13*x[1]*y[1])%P,(x[0]*y[1]+x[1]*y[0])%P)
def divu(x,k):
 a,b=x
 if k%2:assert a%13==0;a,b=b,a//13
 q=13**(k//2)
 assert a%q==b%q==0
 return (a//q,b//q)
def upow(k):return (0,13**(k//2)) if k%2 else (13**(k//2),0)
def val(x):
 if x==O:return 26
 a,b=x;i=0
 while a%13==0:a,b=b,a//13;i+=1
 return i

class Poly:
 def __init__(self,coeff):
  assert len(coeff)<=L
  self.v=coeff+[O]*(L-len(coeff))
 def __bool__(self):return any(q!=O for q in self.v)
 def __add__(x,y):
  if not isinstance(y,Poly):y=const(y)
  return Poly([plus(a,b)for a,b in zip(x.v,y.v)])
 __radd__=__add__
 def __neg__(x):return Poly([sub(O,a)for a in x.v])
 def __sub__(x,y):return x+(-y)
 def __rsub__(x,y):return y+(-x)
 def __mul__(x,y):
  if not isinstance(y,Poly):
   y=scalar(y)
   return Poly([mul(a,y)for a in x.v])
  z=[O]*L
  for i,a in enumerate(x.v):
   if a==O:continue
   for j,b in enumerate(y.v[:L-i]):
    if b!=O:z[i+j]=plus(z[i+j],mul(a,b))
  return Poly(z)
 __rmul__=__mul__
 def shift(x,n):return Poly(([O]*n+x.v)[:L])
 def down(x,n):
  assert all(c==O for c in x.v[:n])
  return Poly(x.v[n:])
def scalar(n):
 g=Fraction(n)
 return (g.numerator*pow(g.denominator,-1,P)%P,0)
def const(n):return Poly([scalar(n)])
def get(e):
 a,b=e
 return Poly([c for t in zip(a+[0]*(22-len(a)),b+[0]*(22-len(b)))for c in (t,O)])
z=const(0);one=const(1)

def prod(f,g):
 h=[z]*(len(f)+len(g)-1)
 for i,a in enumerate(f):
  if a:
   for j,b in enumerate(g):
    if b:h[i+j]+=a*b
 return h
def read(a,b):
 n,p,seq=json.loads(Path(__file__).with_name('square169_z'+str(a)+'.json').read_text(encoding='ascii'))
 assert n==22 and p==13 and len(seq)==21
 H,T,A,g,*W=map(get,seq)
 assert H.v[0][0]%13==a and T.v[0][0]%13==b
 assert not W[15] and not (W[16]-one.shift(2)) and not (W[14]-1)
 assert not (W[13]-A.shift(2)) and not (W[12]-7*Poly([(0,1)])*T)
 return H,g,W,A
def check_input(H,g,W):
 y=[-H,one]
 y2=prod(y,y);y2[0]-=1
 D=[one]
 for _ in range(13):D=prod(D,y2)
 h=[z]*26
 for j in range(1,26,2):
  r=(j-1)//2
  v=Fraction(13*comb(12,r)*(-1)**(12-r),j)
  for k in range(j+1):
   q=const(v*comb(j,k))
   for _ in range(j-k):q=q*(-H)
   h[k]+=q
 # Monic long division of W^2-gH_1 by ((X-H)^2-1)^13, retaining its remainder.
 f=prod(W,W)
 for j,c in enumerate(h):f[j]-=g*c
 for j in range(6,-1,-1):
  q=f[26+j]
  assert q.v[0][0]%13==int(j==2)
  for t,c in enumerate(D):f[j+t]-=q*c
 assert not any(f[13:]) and not f[11]
 return f[:13]
def check_gate(W,A,f):
 # Exterior square root S in increasing powers, computed from the inner W.
 S=[W[j].shift(14-j)for j in range(13)]+[A.shift(3),one,z,one]
 B=[z]*8+[one]
 for j in range(7,-1,-1):
  B[j]=(S[j+8]-prod(B,B)[j+8])*Fraction(1,2)
 J=[a-b for a,b in zip(prod(B,B),S)]
 assert not any(J[7:])
 E=[f[j].shift(12-j) for j in range(13)]
 V=[z]*5
 for j in range(4,0,-1):
  V[j]=E[8+j]
  for k,c in enumerate(B):E[j+k]-=V[j]*c
 assert not V[3] and not E[7] and not any(E[9:])
 def proj(a):return [a[j]-B[j]*a[8] for j in (6,5,3)]
 rows=[]
 for k,(a,b,c) in enumerate(zip(proj(J),proj(E),proj(prod(V,V)))):
  row=[c,-4*b,4*a]
  if k:row=[t.down(3) for t in row]
  rows.append(row)
 return rows
def det(rows):
 if len(rows)==1:return rows[0][0]
 return sum(((-1)**j*a*det([r[:j]+r[j+1:] for r in rows[1:]])for j,a in enumerate(rows[0]) if a),z)
def eliminate(rows):
 polys=[det(rows)]
 for i,j in ((0,1),(0,2),(1,2)):
  a,b=rows[i],rows[j]
  polys.append(det([a+[z],[z]+a,b+[z],[z]+b]))
 out=[]
 for q in polys:
  assert all(c==O for c in q.v[1:41:2]) and q.v[0]==q.v[2]==O
  out.append([divu(c,4)for c in q.v[4:41:2]])
 return out

def length(eqs,n):
 # DVR module O[s]/((u,s)^n,eqs). Eliminate coefficients of s^0,...,s^(n-1).
 rows=[[O]*j+[upow(n-j)]+[O]*(n-j-1)for j in range(n)]
 for f in eqs:
  rows.extend([[O]*j+f[:n-j]for j in range(n)])
 total=0
 for _ in range(n):
  k=min(range(len(rows)),key=lambda i:val(rows[i][0]))
  r=rows.pop(k);m=val(r[0]);assert m<=n
  total+=m
  a=divu(r[0],m)
  assert val(a)==0
  nxt=[]
  for row in rows:
   b=divu(row[0],m)
   nxt.append([sub(mul(a,h),mul(b,k)) for h,k in zip(row[1:],r[1:])])
  rows=nxt
 return total
def check(a,b,d):
 H,g,W,A=read(a,b)
 f=check_input(H,g,W)
 polynomials=eliminate(check_gate(W,A,f))
 c=[length(polynomials,n)for n in (d-1,d,d+1)]
 print('H,T',a,b,'lengths at',d-1,d,d+1,c)
 assert c[0]<c[1]==c[2]
if __name__=='__main__':
 check(2,5,16)
 check(6,4,14)
