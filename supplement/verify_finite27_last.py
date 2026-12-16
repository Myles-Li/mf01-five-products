"""The remaining non-even regular positions for (12,15)."""
if not __debug__:raise RuntimeError("enable assertions")
from frob_square import *
T=nmod_mpoly_ctx.get(('a','t'),13);a,t=T.gens();one=0*a+1;o=a*0
b=-1-a;t=-b**2
F,j,E,S,M,proj,last=quad_obst(a,b,t,one,'direct')
def W(t):return [o if i%2 or i==0 else comb(13,i//2)//13*t**(13-i//2)for i in range(25)]
R=product_poly([f-g for f,g in zip(W(-one),W(t))],M)
A=[o]*26+[one]
G=[A,[o]+A,[o]*13+[one],[o]*13+M,R,[one*(-1)**(i+1)for i in range(26)]]

h=a**2+a+2
def red(g):return g%h
def choose(p):
 return [red(v) for v in p]
def mult(f,g):
 return choose(product_poly(f,g))
assert all((g**13%h)for g in [b,b+1,b-1])
assert len(h.factor()[1])==1 and h.factor()[1][0][1]==1
# S=(X-b)^8(X+b)^7(X-1)
def tail(k):
 p=[one,-2*one,one]
 for _ in range(16-k):p=mult(p,[-b,one])
 for _ in range(14):p=mult(p,[b,one])
 return p
U=G[:1]+G[2:5]+[tail(9),tail(10),G[5]]
P,L,_=zip(*(proj(f)for f in U))
V=[choose(r)for r in zip(*P)]+[[one,one/2,o,o,o,o,one/2]]
z=[red((-1)**l*determinant([r[:l]+r[l+1:]for r in V])) for l in range(7)]
q=choose(last([sum(v*g for v,g in zip(z,r))for r in zip(*L)]))
assert not red(F)
assert choose(parallel(E,j))==[3*a+9,7*a+2]
assert z==[4*a+6,6*a+5,9*a+2,9*a,6*a+5,6*a+7,12*a+9]
assert choose(parallel(E,q))==[10*a,7*a+11]
print('collision',z,q,choose(parallel(E,q)))

T=nmod_mpoly_ctx.get(('u',),13);u,=T.gens();o=0*u;I=o+1
F,j,E,S,M,proj,last=quad_obst(I,o,o,I,'direct')
assert not F and j==[o,o,I] and E==[I,2*I,3*I]
K=[sum(M[i-2*l]*((-1)**(13-l)*comb(13,l)//13)for l in range(1,7)if 0<=i-2*l<=6)for i in range(13)]
for V in [[o]*9+[I,11+8*u,3+u,9+12*u+12*u**2+2*u**3],[o]*12+[I]]:
 U,L,_=zip(*(proj(f)for f in [V,K,[I]*13]))
 U=[r[-2:]for r in U]
 z=[determinant([U[(k+1)%3],U[(k+2)%3]])for k in range(3)]
 assert z[0]==5
 q=last([sum(f*g for f,g in zip(z,r))for r in zip(*L)])
 f,g=parallel(E,q)
 assert f.gcd(g)==1
 print("quartic",z,f,g)

