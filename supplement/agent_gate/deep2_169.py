"""Independent gate directions for a nonzero constant on the second chart."""
from flint import nmod_poly
if not __debug__:
    raise RuntimeError("enable assertions")
from fractions import Fraction
from math import comb
# Reference polynomial X^26 (X+1)^2; take a square root and truncate its square root.
H=[Fraction(1)]
for j in range(1,8):H.append(H[-1]*(3-2*j)/(2*j))
def red(u):return u.numerator*pow(u.denominator,-1,13)%13
J=[red(sum(H[i]*H[k-i] for i in range(k-7,8))/13)for k in (8,9,10)]
assert J==[5,7,3]
X=nmod_poly([0,1],13)
K=(X+1)**7
V=nmod_poly([(-1)**j*(j+1)for j in range(13)],13)
assert V[12]==0 and V[11]==1 and V[10]==11
def vec(R):return [int(R[k])for k in (6,5,4)]
def det(A,B):return (A[0]*B[1]-A[1]*B[0])%13
for F in (X**10,V-X**11):
 U,E=divmod(F,K)
 e,q=vec(E),vec(U*U)
 assert det(e,q) and det(e,J)
 print("e",e,"q",q,"d(e,q)",det(e,q),"d(e,j)",det(e,J))
# Reconstruct the first 3 rows of the deep table with scalar dual perturbations.
# At the constant origin, linearization uses multiplication by twice a monic Y of degree 13.
def inner(hp,mp):
 one=Fraction(1)
 P=[Fraction(0)]*33
 for i in range(14):
  P[2*i]=one*comb(13,i)*(-1)**(13-i)
  P[2*i+1]=P[2*i]*mp
 for i in range(13):P[2*i+1]+=one*(-2+hp)*comb(12,i)*13*(-1)**(12-i)/(2*i+1)
 return P
def prd(Y,U,j):return sum(Y[i]*U[j-i]for i in range(max(0,j-16),min(j+1,17)))
P=inner(0,0);Y=[Fraction(0)]*17;Y[13]=Fraction(1)
for j in range(25,12,-1):Y[j-13]=(P[j]-prd(Y,Y,j))/2
assert all(prd(Y,Y,j)==P[j] for j in range(13,30))
rows=[12,11,10]
tab=[[red((prd(Y,Y,j)-P[j])/169)]for j in rows]
for args in [(1,0),(0,1)]:
 dP=[a-b for a,b in zip(inner(*args),P)]
 dY=[Fraction(0)]*17
 for j in range(29,12,-1):dY[j-13]=dP[j]/2-prd(Y,dY,j)
 assert all(2*prd(Y,dY,j)==dP[j]for j in range(13,30))
 for k,j in enumerate(rows):tab[k].append(red((2*prd(Y,dY,j)-dP[j])/13))
assert tab==[[5,2,0],[4,0,10],[8,5,0]]
print("deep matrix",tab)
