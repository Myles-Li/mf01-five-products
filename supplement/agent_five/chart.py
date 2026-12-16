"""Eliminate a6 in the characteristic-13 chart for (12,15), with two symbolic checks.
From MF-01 run python -B agent_five/chart.py with tmp/deps on PYTHONPATH.
All identities are in the polynomial ring. Only the last example is pointwise.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from flint import nmod_mpoly_ctx,ctx
from verify_ordinary27_zero import data_gen
from ordinary180_five import universal
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
T=nmod_mpoly_ctx.get(tuple('zabcdef'),13)
z,a,b,c,d,e,f=T.gens()
one=z**0
weights=(1,1,2,3,4,5,6)
W=[one,a,b,c,d,e,f]
h=sum((6-i)*W[i]*z**(7-i) for i in range(6))
g=sum((7-i)*W[i]*z**(6-i) for i in range(7))
# h = a7 and g = A'(z). In the order (z,a,...,f), f is the last variable.
Q=[]
for i in range(6):
 Q.append(W[i]+(2*z*Q[-1] if i else 0)-(z*z*Q[-2] if i>=2 else 0))
assert h==z*z*Q[5] and f-g==z*z*Q[4]-2*z*Q[5]

def coeff(X,Y,j):
 return sum((X[i]*Y[j-i] for i in range(max(0,j-len(Y)+1),min(j+1,len(X)))),0*z)

def trunc(X,Y,n):
 return [coeff(X,Y,i) for i in range(n+1)]

def power(X,k,n):
 R=[one]
 for i in range(k):R=trunc(R,X,n)
 return R

def high_direct():
 # Compute P from the original x^12(x-z)^15 Q + g(x^26-2z^13 x^13).
 P=Q[:]
 for _ in range(15):P=trunc(P,[one,-z],len(P))
 P[6]+=g
 P[19]-=2*g*z**13
 want=W+[h]+[z*0]*5+[-x*z**13 for x in W]+[-h*z**13]
 want[19]-=g*z**13
 assert P==want
 return P

def independent():
 P=high_direct()
 # S^2=P mod y^17, C^4=P mod y^9 via Frobenius.
 H=power(P,7,16)
 for i in range(13,17):H[i]-=a**13*H[i-13]/2
 C=power(P,10,8)
 assert trunc(H,H,16)==P[:17] and trunc(C,C,8)==H[:9]
 # Positive quotient L and the E_7 condition use the first six coefficients
 # of (G_12+G_11*y+...)/C. 1/C=P^3 mod y^6 since C=P^10.
 G=[coeff(H,H,i)-(P[i] if i<len(P) else 0) for i in range(17,26)]
 V=trunc(G[3:],power(P,3,5),5)
 return {9:coeff(C,C,9)-H[9],17:G[0],18:G[1],19:-G[2],21:V[1]-C[1]*V[0]/2,25:V[5]}

def primary():
 _,_,F,_,_,_,_,gamma=universal()
 vals=[a,b,c,d,e,f,h,z**13]
 X={i:R.compose(*vals) for i,R in F.items()}
 X[19]=gamma.compose(*vals)-g*z**13
 return X

def audit_high(X):
 assert X==independent()
 _,U,*rest=data_gen(1)
 assert X=={i:(-R if i==19 else R).compose(z,*Q[1:],g) for i,R in U.items()}

def weight(F):
 w={sum(i*j for i,j in zip(m,weights)) for m in F.monoms()}
 assert len(w)==1
 return w.pop()

def chart(X):
 D=10*a**3+3*a*b+2*c
 J=X[9]
 B=J-f*D
 assert B.degrees()[-1]==0
 C=X[18]/8
 assert C//f**3==one
 def remainder(U):
  assert U.degrees()[-1]<=3
  return U-(U//f**3)*C
 R={i:remainder(X[i]) for i in (17,19,21,25)}
 R[18]=J*f**2-D*C
 I=R[17]//f**2
 assert I.derivative(5)==11*one
 def atD(U):
  return U.compose(z,a,b,c-D/2,d,e,f)
 def atDI(U):
  return atD(U).compose(z,a,b,c,d,e-atD(I)/11,f)
 K=R[19]//f**2
 V=a**4+7*a**3*z+10*a*a*b+4*a*a*z*z+5*a*b*z+2*a*z**3+2*b*z*z+d+3*z**4
 assert atDI(K)==5*z*z*(a+6*z)*V
 ratios={18:4*a*a+b,21:6*a*a+2*b,25:5*a**6+11*a**4*b+9*a*a*b*b+2*a*a*d+5*b**3+2*b*d}
 M={}
 for i in (18,21,25):
  target=6*(a+3*z)**13 if i==25 else 0*z
  U=R[i]-ratios[i]*R[19]
  p=U//f**2-target
  assert not atDI(p)
  s=atD(p)//atD(I)
  t=(p-s*I)//D
  assert p==s*I+t*D
  M[i]=U-s*R[17]-t*f*J
  assert M[i]//f**2==target
 for i,expected in ((18,5*(a*a+10*b)),(21,a*a+9*b)):
  p=atDI(M[i]//f)-expected*(a+9*z)**13
  assert not p%atDI(K)
 # Keep the unmodified R[25] to avoid multiplying by large polynomials.
 def remove(U):
  n=U.degrees()[-1]
  return sum((U//f**i%f)*D**(n-i)*(-B)**i for i in range(n+1))
 rows=[remove(r) for r in (R[17],M[18],M[21],R[19],R[25])]
 assert [weight(r) for r in rows]==[23,24,24,25,31]
 assert all(r.degrees()[-1]==0 for r in rows)
 return D,B,rows

def check():
 X=primary()
 audit_high(X)
 print("Six rows agree symbolically with Frobenius roots and original Q variables.")
 D,B,rows=chart(X)
 print("Projection (weight, terms, e-degree):",[(weight(r),len(r),r.degrees()[5])for r in rows])
 point=(8,1,8,8,2,9,9)
 def value(p):return int(p(*point))
 assert value(D)==11 and -value(B)*pow(value(D),-1,13)%13==point[-1]
 assert (value(h),value(g))==(4,11) and all(not value(r) for r in rows)
 assert all(not value(r) for r in X.values())
 print("The rejected point is retained by all six high rows, D=11.")

if __name__=='__main__':check()
