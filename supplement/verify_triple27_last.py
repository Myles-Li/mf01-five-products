"""Remaining branch alpha=12. Direct two-residue expansion over Z/(13^2)."""
from verify_even27 import tail,mod
from frob_square import determinant
from math import comb
if not __debug__:raise RuntimeError("enable assertions")
from flint import nmod_mpoly_ctx
T=nmod_mpoly_ctx.get(('a','b','c','d','t'),169)
a,b,c,d,t=T.gens();o=0*t;I=o+1
def step(s,x,y):return [I,-3*s*I,3*I+x*t*t,s*(-I-x*t*t+y*t**3)]
A=step(1,a,b);B=step(-1,c,d)
P=[sum(A[i]*B[k-i]for i in range(max(0,k-3),min(3,k)+1))for k in range(7)]+[o]*25
def trim(g,j):return T.from_dict({tuple([*m[:4],0]):int(v) for m,v in g.to_dict().items() if m[-1]==j})
def cut(g):return T.from_dict({m:v for m,v in g.to_dict().items()if m[-1]<=11})
def rt(f,d):
 g=[I]
 for i in range(1,d+1):
  g.append(cut((f[i]-sum(g[j]*g[i-j]for j in range(1,i)))*85))
 return g
S=rt(P,25);R=rt(S,8)
F=cut(S[21]-2*S[19]+S[17]-sum(S[25-j]*R[j]for j in range(9)))

U=lambda a,b:a*b*(a**3-3*b*b)
assert trim(F,2)==130*(a-c)
assert not any(trim(F,j) for j in (0,1))
assert all(int(v)%13==0 for v in (F-10*t**11*(U(a,b)-U(c,d))).coeffs())
assert (pow(2,10,13)*pow(10,-1,13)+pow(4,-1,13))%13==11
print("direct expansion: 13/4 at weight two, 10*delta(u11) at weight eleven")

T,R=tail(12)
h,z=mod(R[7,5]).context().gens()
assert all(mod(R[7,i])==(6-i)*z*z*(h+z)**(5-i) for i in range(6))
for i in range(6):
 assert mod(R[9,i])==h*h*mod(R[7,i])
assert mod(R[9,6]-T.gens()[0]**2*R[7,6],13)==10*h**3
assert all(mod(R[j,i])==h**(j-7)*mod(R[7,i]) for i in range(6)for j in [8,10,11,12])
def p(j):return [comb(j,k)*7%13 for k in (6,5,3)]
T0p=[(x-3*y+3*w)%13 for x,y,w in zip(p(9),p(8),p(7))]
X,V=p(12),p(11)
assert T0p==[4,4,4] and X==[7,6,6] and V==[10,10,11]
assert determinant([X,V,T0p])%13
for r in ([9,2,9],[10,8,10]):
 assert determinant([X,V,r])%13 and determinant([X,T0p,r])%13
assert determinant([[8,1,0],[8,1,1],[8,3,1]])%13
print("two Frobenius columns and the x^23 correction checked")

# Full coefficient identity at arbitrary h,z. Test one input monomial at a time.
M=nmod_mpoly_ctx.get(('x','h','z'),13)
x,h0,z0=M.gens()
y=x-h0
for i in range(7):
 n=x**(6-i)
 K=z0**2*n.derivative(0).compose(h0+z0,h0,z0)
 Q=(y**13-z0**13)*(y**13*n+K*y**12)-(z0**13*(h0+z0)**(6-i)+z0**12*K)*y**13
 for j in range(7,30):
  d=sum([int(v)*h**b*z**c for (a,b,c),v in Q.to_dict().items() if a==32-j],0*h)
  assert d==mod(R[j,i]),(i,j,d,mod(R[j,i]))
print("all seven directions in translated identity OK")


