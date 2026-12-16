"""Finish (12,15) at x^16 (x-1)^16, after verify_finite27_order12."""
if not __debug__: raise RuntimeError("enable assertions")
from fractions import Fraction
from math import comb
from verify_finite27_square import endpoint,x,a,b,chunk,cf,determinant,I,nmod_mat
ids,F,j,G,L,E,last=endpoint(12,0,2)
A,B,C=x,a,b
z=[6*A+5*B,11*A+5*B,10*A+4*B-C,-A-B,-2*A-4*B,A,B,C]
assert all(not sum(v*w for v,w in zip(row,z))for row in G)
e=[sum(v*w for v,w in zip(row,z)) for row in zip(*E)]
l=[sum(v*w for v,w in zip(row,z)) for row in zip(*L)]
q=last(l)
v=[12*I,3*I,8*I]
assert determinant([v,e,q])==6*(A+3*B)*(A+6*B)*(A+9*B)
assert l==[-B,2*B,6*A+5*B,9*A+12*B]
assert q==[A*B+B**2,6*A*B,11*A**2+10*A*B+4*B**2]
assert e==[5*A+2*B+12*C,A+3*B+3*C,2*A+6*B+8*C]
assert nmod_mat([[int(d(0,0,0))for d in r[:5]]for r in G],13).rank()==5
assert all(r[2]==r[-1] for r in G)
Y=x-1;B0=x**4*Y**4;S=B0**2
def low(f):
 V=chunk(f%B0);return [V[7],V[6],V[5],V[3]-cf(B0,7)*V[4]/2]
right=low(S//Y**5)
left=low(S//x**5)
second=low(S//x**6)
assert [g-h for g,h in zip(left,right)]==[0]+v
v2=[g-second[0]*h for g,h in zip(second[1:],right[1:])]
assert v2==[5,10,2] and determinant([v,v2,e])==12*A+10*B
assert e[0]*3-e[1]*12==3*A+9*B
print("high rank, determinant, two low directions OK")
from flint import nmod_mpoly_ctx
T=nmod_mpoly_ctx.get(('u','v','p','d'),13)
u,v,p,d=T.gens();o=0*v;I=o+1
def rt(W,n):
 s=[I]
 for i in range(1,n+1):s.append(((W[i] if i<len(W)else o)-sum(s[k]*s[i-k]for k in range(1,i)))/2)
 return s
def mul(A,B):return [sum((A[j]*B[i-j]for j in range(len(A))if 0<=i-j<len(B)),o) for i in range(len(A)+len(B)-1)]

def red(f):return f.subs({'p':0,'d':0})
def deriv(H):
 return red(determinant([[H[k].derivative(i)for i in [2,3]]for k in [9,10]]))
W=mul([I,u,v],[I,u,v])
W[3]+=p;W[4]+=d
h=rt(W,13);D=rt(h,8)
assert not any(red(g) for g in h[9:])
assert deriv(h)==10*v**6
assert red(D[5]).subs({'v':0})==8*u**5
W=mul([I,u],[I,2*v,v*v+p,d])
h=rt(W,13);D=rt(h,8)
assert not any(red(g) for g in h[9:13])
assert red(h[13])==6*u**13 and red(D[5])==5*(u-v)**5
assert deriv(h)==10*u**7*(u-v)**7
print("square and split factors OK")

R=rt([I,o,u,v],12);T=rt(R,8)
factor=u**3+10*v**2
assert R[9:]==[10*v*factor,8*u**2*factor,u*v*factor,7*(u**3+7*v**2)*factor]
assert T[5:7]==[-u*v,3*u**3+6*v**2]
W=mul([I,3*I,3+u,1+u+v],[I,p])
h=rt(W,13);D=rt(h,8)
for seq,base,n in [(h,R,8),(D,T,4)]:
 for j in range(n+1,len(base)):
  assert red(seq[j])==sum((-1)**(j-i)*comb(j-n-1,j-i)*base[i]for i in range(n+1,j+1))
assert [int(f.derivative(2)(0,0,0,0))for f in h[9:13]]==[7,0,0,0]
bino=Fraction(1)
for i in range(1,13):
 bino*=Fraction(5-2*i,2*i)
 if i>=9:
  y=bino/13
  assert y.numerator*pow(y.denominator,-1,13)%13==[5,6,6,5][i-9]
print("triple root coefficients and common factor OK")

