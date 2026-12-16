"""Stand-alone coefficient audits for reducing the (10,17) case to the ordinary chart.
No imports from the project and no cached coefficient files.
"""
from fractions import Fraction as Rat
from math import comb
from flint import nmod_mat,nmod_poly,nmod_mpoly_ctx,ctx
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
def mod(r,p=13):
 t=Rat(r)
 assert t.denominator%13
 return t.numerator*pow(t.denominator,-1,p)%p
def rising(n,j):return comb(n+j-1,j)if j>=0 else 0
def shift(p,h):
 return [sum(x*comb(i,j)*h**(i-j)for i,x in enumerate(p)if i>=j)for j in range(len(p))]
def basis():
 P=[]
 for i in range(7):
  f=[Rat(0)]*33
  for h in range(i+1):
   for j in range(17):
    k=10+i-h+j
    f[k]+=Rat((26+i)*rising(16,h)*comb(16,j)*(-1)**(16-j),k)
  assert f[26:]==[int(i==j)for j in range(7)]
  assert not any(f[:10]) and not any(shift(f,1)[1:17])
  assert all(x.denominator%13 for x in f)
  if i:
   assert sum((-1)**j*comb(3,j)*comb(i+j-1,2)for j in range(4))==0
  P.append(f)
 assert [mod(x)for x in P[0]]==[(-2*(i==13)+(i==26))%13 for i in range(33)]
 assert mod(sum(P[0]))==12
 print('seven Hermite basis polynomials, exact endpoint orders and 13-integrality checked')
 # At large or small absolute shift H, derive coefficients of the transfer in H,Z
 # by translating the seven x=0,Z endpoint basis polynomials.
 def R(j,i):
  # dictionary Z exponent -> scalar coefficient; H degree follows by homogeneity
  out={}
  for k in range(i,7):
   # translating y^(32-i) to x=y-H contributes C(32-i,32-k) H^(k-i)
   for t in range(32-j,33-k):
    d=32-k-t
    v=comb(32-i,32-k)*P[6-k][t]*comb(t,32-j)*(-1)**(t-32+j)
    out[d]=out.get(d,0)+v
  return {j:v for j,v in out.items()if v}
 def second(j,i):
  def coef(k,m,n,r):
   if k<0:return 0
   return sum(comb(p,r)*(rising(m,k-p)*rising(n,p)if m>0 else
    comb(-m,k-p)*comb(-n,p)*(-1)**k)for p in range(r,k+1))
  out={}
  for k in range(j-i+1):
   out[k]=Rat(32-i,32-j)*sum(coef(t,9,16,l)*coef(j-i-t,-9,-16,k-l)
     for t in range(7-i)for l in range(min(k,t)+1))
  return {k:v for k,v in out.items()if v}
 for j in range(7,30):
  for i in range(7):
   r=R(j,i)
   assert r==second(j,i)
   assert all(x.denominator%13 for x in r.values())
   if j%2 and i in (0,2,4):
    assert mod(r.get(0,0))==(-2*(j==13+i))%13 and not mod(r.get(1,0))
   if i==6:
    assert all(mod(r.get(k,0))==(-2*(j==19)*comb(13,k))%13 for k in range(j-i+1))
 print('161 shifted transfer coefficients checked by two exact rational formulas')
 # P0 at x=(X+1)/2, translated to the centred convention.
 Y=[v*Rat(2)**(26-i)for i,v in enumerate(P[0])]
 X=shift(Y,1)
 A=[0]*33
 for i in range(14):A[2*i]=comb(13,i)*(-1)**(13-i)
 H=[(a-y)/2 for a,y in zip(A,X)];H[0]-=Rat(3,2)
 assert [mod(x)for x in H]==[int(i==13)+6*(i==0)for i in range(33)]
 assert mod(sum(H))==7
 print('centred endpoint convention H mod 13 checked')
def sqrt(f):
 n=f.degree()//2
 x=nmod_poly([0,1],13);q=x**n
 # Newton corrections one coefficient at a time.
 for i in range(n-1,-1,-1):q+=x**i*((f-q*q)[n+i]*7)
 return q
def audit_points():
 x=nmod_poly([0,1],13)
 def high(P):
  S=sqrt(P);B=sqrt(S);G=S*S-P;J=B*B-S;L,E=divmod(G,B)
  L-=L[0];c=B[7]*7
  assert J.degree()<=6 and G.degree()<=12 and L[3]==c*L[4] and not E[7]
  def pi(Q):
   m=Q%B
   return [int(m[6]),int(m[5]),int(m[3]-c*m[4])]
  return int(nmod_mat([pi(J),pi(E),pi(L*L)],13).det())
 Q=x**5+10*x**4+10*x**3+4*x*x+7*x+12
 P0=x**10*(x-1)**17*Q
 P1=x**11*(x-1)**17*(x**4+2*x**3+8*x**2+11*x+6)+7*(x**26-2*x**13)
 for P,det in ((P0,1),(P1,10)):
  assert high(P)==det
  for s in range(1,13):
   for h in (0,1,6,12):
    W=sum((P[i]*(s*x+h)**i for i in range(33)),x*0)*pow(s,-32,13)
    # all three rows carry the same coordinate weight shifts 0,1,3.
    assert high(W)==det*pow(s,-82,13)%13
 print('finite equal-value and order-gain exceptions: determinants 1 and 10, 96 affine checks')
 a=[(1,9,11),(3,10,5)]
 assert nmod_mat([list(r)for r in a],13).rank()==2
 assert all(6*sum(comb(4,j)*comb(8,3-j)*v**(3-j)for j in range(4))%13==c for v,c in [(1,7),(4,9)])
 print('x^12(x-1)^20 exceptional endpoint tail nonvanishing checked')
def infinity():
 # b-classification over the algebraic closure, not just the prime field.
 z=nmod_poly([0,1],13)
 D=[z**0,z**0,z]
 R=[z**0]
 for _ in range(7):
  R=[sum((x*R[i-j]for j,x in enumerate(D)if 0<=i-j<len(R)),z*0)for i in range(10)]
 assert R[9] and not R[9].gcd((z*(z-6)*(z-10))**9).degree()<R[9].degree()
 assert all(not R[9](v)for v in (0,6,10))
 T=nmod_mpoly_ctx.get(('p','l','k'),13)
 p,l,k=T.gens();mon=[p*p,p*l,p*k,l*l,l*k,k*k]
 coeffs=((12,8,2,12,1,6),(11,9,0,11,8,6),(10,3,5,12,6,12))
 forms=[sum(v*m for v,m in zip(line,mon))for line in coeffs]
 m=[(i,j,4-i-j)for i in range(5)for j in range(5-i)]
 M=nmod_mat([[int((u*v).to_dict().get(i,0))for i in m]for u in forms for v in mon],13)
 assert M.rank()==len(m)==15
 print('non-even zero-constant square: b roots 0,6,10 only; C-unit directional rank 15')
def finite_triple():
 k=7*(1+1+3)%13
 assert mod(10*k-Rat(11,4)-Rat(1,4)-Rat(6,16))==7
 A=[[6,11,0],[12,7,11],[7,0,12],[12,8,6]]
 for h in (0,1):
  V=[a+h*b for a,b in zip((9,7,11,7),(1,-6,-11,-3))]
  assert nmod_mat([row+[v]for row,v in zip(A,V)],13).det()==5
 print('finite triple: derivative obstruction 7; third-layer determinant 5')
if __name__=='__main__':
 basis();audit_points();infinity();finite_triple()

