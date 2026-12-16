"""Cubic-fibre test for the k=1,2,3 ordinary chart in characteristic 13.
Examples use F_13 data. The gcds test all roots, including points in extensions.
"""
from flint import nmod_poly,nmod_mat
from verify_universal27_shift import pw,conv,prod,forms
from itertools import combinations,permutations
if not __debug__:raise RuntimeError("enable assertions")
x=nmod_poly([0,1],13);O=0*x;I=x**0
def idx(A,i):return A[i]if 0<=i<len(A) else O
def inv(a):return pow(int(a),-1,13)
def det(rows):
 return sum(((-1)**sum(i>j for k,i in enumerate(p)for j in p[k+1:])*
             rows[0][p[0]]*rows[1][p[1]]*rows[2][p[2]]*rows[3][p[3]]
             for p in permutations(range(4))),O)
def suppress(d,f):
 while d.degree()>0:
  r=d.gcd(f)
  if r.degree()<1:break
  d=d//r
 return d
def matrix_open(d,rows,a):
 """Test for a geometric point by linear algebra only. d is monic of degree 3."""
 assert d.degree()==3
 vec=lambda y:[int(y[i])for i in range(3)]
 B=nmod_mat([vec((t*x**j)%d)for t in rows for j in range(3)]+[[0]*3],13)
 C=nmod_mat(B.tolist()+[vec(pow(a,3,d))],13)
 return C.rank()>B.rank()
def check_rank():
 from itertools import product
 tests=0
 for d in (x**3,(x+1)**2*(x+2),x*(x*x+2),x**3+x+1):
  for f,a in product([O,I,x,x+1,x*x+2,x*(x+1),d],repeat=2):
   for g in [O,x+2,f**2]:
    rows=[f,g]
    assert matrix_open(d,rows,a)==(suppress(d.gcd(f).gcd(g),a).degree()>0)
    tests+=1
 print("boundary tests",tests)
def cubic(k,base):
 assert k in (1,2,3) and len(base)==4+k
 n=6+k
 W=[I]+[t*I for t in base[:5]]+[x]+[t*I for t in base[5:]]+[O]
 c=pw(W,10,9)[9]
 W[-1]=I
 slope=pw(W,10,9)[9]-c
 assert slope.degree()==0
 W[-1]=-c*inv(slope[0])
 assert W[-1].degree()<=1 and not pw(W,10,9)[9]
 U=pw(W,7,25)
 d=U[4]*U[18]-U[5]*U[17]
 assert d.degree()==3
 d*=inv(d[3])
 t=U[17]*inv(U[4][0])
 v=2*t-W[1]**13
 gamma=2*(U[19]-t*U[6])
 return W,d,v,gamma
def fibre(k,base,r=None):
 if r is None:r=1+k
 W,d,v,gamma=cubic(k,base)
 n=6+k
 assert len(W)==n+1
 d0=d
 open_condition=v*gamma*W[n]
 d=suppress(d,open_condition)
 P=W+[O]*(13-len(W))+[-v*m for m in W]+[O]*(20-len(W))
 P[19]-=gamma
 assert len(P)==33
 F,L,j,e,q=forms(P)
 assert all(not F[i]%d0 for i in (9,17,18,19))
 equations=[F[21],F[25]]
 for t0 in equations:d=d.gcd(t0)
 pre=d
 # A=X^n+...+W_n. Require that v*A - gamma*X^k vanish to order >=r
 # at z with z^13=v. Use Hasse derivatives, then Frobenius.
 for l in range(r):
  from math import comb
  y=sum(((v*W[i]-(gamma if i==n-k else O))**13*v**(n-i-l)*comb(n-i,l)
          for i in range(n-l+1)),O)
  equations.append(y)
  d=d.gcd(y)
 endpoint=d
 rows=[]
 for a,b,c in zip(j,e,q):
  rows.extend(([a,-b,c,O],[O,a,-4*b,c]))
 for sub in combinations(rows,4):
  t0=det(sub)
  equations.append(t0)
  d=d.gcd(t0)
 assert matrix_open(d0,equations,open_condition)==(d.degree()>0)
 return d0,pre,endpoint,d

def seed(k,point,z=1):
 a,b,c,d,e,g=point
 # These six coefficients refer to the original chart z=1.
 V=nmod_poly([1,-1],13)**(k+1)*nmod_poly([1,a,b,c,d,e],13)+g*x**6
 W=[int(V[i])*pow(z,i,13)%13 for i in range(7+k)]
 base=W[1:6]+W[7:-1]
 D,t,s,final=fibre(k,base)
 assert not D(W[6])and not t(W[6])and not s(W[6])and final(W[6])
 W0,p,v,ga=cubic(k,base)
 assert int(W0[-1](W[6]))==W[-1] and int(v(W[6]))==z
 assert int(ga(W[6]))==g*pow(z,19,13)%13
 if z==1:print(k,point,base,"cubic",D,"after endpoint",s,"after gate",final)
def check_companion():
 # Include exact orders, higher order roots, and zero as a non-target root.
 count=0
 for n in (7,8,9):
  for z in range(1,13):
   for s in range(n+1):
    D=(x-z)**s*x**(n-s)
    T=[[int((x**(j+1)%D)[i])for j in range(n)]for i in range(n)]
    T=nmod_mat(T,13)
    assert (T**13-(T**0)*z).rank()==n-s
    count+=1
 print("companion checks",count)
if __name__=='__main__':
 check_companion()
 check_rank()
 for z in range(1,13):
  for k,pt in [(1,(7,5,2,1,6,2)),(2,(1,10,12,9,7,8)),(2,(1,6,3,8,7,7))]:
   seed(k,pt,z)
 print("36 scaled tests passed")

