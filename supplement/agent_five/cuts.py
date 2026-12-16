"""Cut D=B=0 from the five-equation projection with ten determinant identities.
Run from MF-01 via python -B agent_five/cuts.py with tmp/deps on PYTHONPATH.
The high determinants stay factored unless explicitly requested.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from agent_five.chart import primary,chart,T,z,a,b,c,d,e,f,one,h,weight
from itertools import combinations,product
if not __debug__:raise RuntimeError("enable assertions")

def cf(P,i):return P//f**i%f

def mult(P,C):
 # f*P (mod C), where C is monic cubic and P has degree at most two.
 assert C//f**3==one and P.degrees()[-1]<=2
 return f*P-(P//f**2)*C

def system(X):
 D,B,rows=chart(X)
 C=X[18]/8
 R={i:X[i]-(X[i]//f**3)*C for i in (17,19,21,25)}
 R[18]=f*f*X[9]-D*C
 R[23]=mult(R[17],C)
 I=cf(R[17],2)
 K=cf(R[19],2)
 def onD(p):return p.compose(z,a,b,c-D/2,d,e,f)
 assert not onD(h-7*K-(6*a*a+12*b)*I)
 assert not onD(B-(4*a*a+b)*K-(9*a**4+a*a*b+7*b*b+12*d)*I)
 # Replace f*R17 by a linear row without any assumption on the point.
 # For 18 and 21 we recover the rows of chart.py independently.
 u={18:4*a*a+b,21:6*a*a+2*b,23:12*a**4+9*b*b+11*d}
 s={18:9*a**4+a*a*b+7*b*b+12*d,23:a**6+12*a**4*b+5*a*a*b*b+10*a*e+6*b**3}
 M={}
 for i in (18,21,23):
  p=R[i]-u[i]*R[19]
  if i==21:s[i]=onD(cf(p,2))//onD(I)
  q=p-s[i]*R[17]
  t=cf(q,2)//D
  M[i]=q-t*f*X[9]
  assert M[i].degrees()[-1]==1 and weight(M[i])==(21 if i<23 else 23)
 assert [D*cf(M[i],0)-B*cf(M[i],1) for i in (18,21)]==rows[1:3]
 return D,B,C,R,M

def determinant(A):
 n=len(A)
 assert n in (2,3)
 if n==2:return A[0][0]*A[1][1]-A[0][1]*A[1][0]
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3])for i in range(3))

def matrices(C,R,M):
 for i,j in combinations((18,21,23),2):
  yield 'pair_%s_%s'%(i,j),[[cf(M[k],m) for m in range(2)]for k in (i,j)]
 for i in (19,21,23):
  yield 'add_%s'%i,[[cf(R[k],m) for m in range(3)]for k in (17,i,25)]
 for i in (19,21,23,25):
  yield 'stable_%s'%i,[[cf(p,m) for m in range(3)]for p in (R[17],R[i],mult(R[i],C))]

def check_matrices():
 X=primary()
 D,B,C,R,M=system(X)
 W=list(matrices(C,R,M))
 weights=[36,38,38,43,45,47,43,47,51,55]
 for (name,A),w in zip(W,weights):
  assert w==sum(weight(r[0])for r in A)-6*sum(range(len(A)))
  assert all(weight(p)+6*j==weight(row[0])for row in A for j,p in enumerate(row))
  if len(A)==2:
   H=determinant(A)
   assert weight(H)==w
   print(name,"weight",w,"terms",len(H))
 def val(P,point):return int(P(*point))
 def check(point):
  return [determinant([[val(p,point)for p in row]for row in A])%13 for _,A in W]
 seed=(8,1,8,8,2,9,9)
 assert all(not x for x in check(seed))
 rows=chart(X)[2]
 second=42*z**5+30*a*z**4+20*b*z**3+12*c*z*z+6*d*z+2*e
 for a1,b1,d1 in product(range(1,13),range(13),range(13)):
  if (4*a1*a1+b1)%13==0:continue
  c1=-(10*a1**3+3*a1*b1)*7%13
  p=(1,a1,b1,c1,d1,0,0)
  slope=val(B.derivative(5),p)
  if not slope:continue
  e1=-val(B,p)*pow(slope,-1,13)%13
  p=(1,a1,b1,c1,d1,e1,0)
  assert val(D,p)==val(B,p)==0
  if val(h,p) and val(second,p) and all(check(p)):
   assert all(not val(row,p)for row in rows)
   print("Point with D=B=0 and h*d9*A'' nonzero",p[:-1],"all five rows vanish, cuts",check(p))
   return
 raise AssertionError('no witness')

def check_structure():
 # Abstract rank argument over F2. All cubics and quadratic first rows,
 # including nonseparable cubics. Existence of a root over the algebraic
 # closure is tested by the gcd, not by evaluating roots in the prime field.
 from flint import nmod_poly
 p=2
 L=[nmod_poly(list(a),p) for a in product(range(p),repeat=3)]
 F=nmod_poly([0,1],p)
 rows=[list(int(r[i])if i<len(r)else 0 for i in range(3)) for r in L]
 def det(U,V,W):
  return determinant([rows[U],rows[V],rows[W]])%p
 vals={tuple(t):i for i,t in enumerate(rows)}
 def ix(r):return vals[tuple(int(r[i]) if i<len(r) else 0 for i in range(3))]
 hits=tot=0
 for y in L:
  cube=F**3+y
  shifted=[ix((F*r)%cube)for r in L]
  for i0 in range(len(L)):
   if not rows[i0][2]:continue
   for i1,i2,i3 in product(range(len(L)),repeat=3):
    ids=(i1,i2,shifted[i0],i3)
    ok=not any(det(i0,u,v) for u,v in combinations(ids,2))
    ok=ok and not any(det(i0,u,shifted[u]) for u in ids)
    g=cube
    for s in (i0,i1,i2,i3):g=g.gcd(L[s])
    assert ok==(g.degree()>0)
    tot+=1;hits+=ok
 print("Abstract rank criterion vs. gcd over F2:",tot,"cases,",hits,"proper ideals")
if __name__=='__main__':
 check_matrices()
 check_structure()
