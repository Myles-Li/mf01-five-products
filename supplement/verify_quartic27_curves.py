"""Separated quartic scale, two extra nonsquare families for (12,15)."""
from flint import nmod_mpoly_ctx
from math import comb
from itertools import combinations
from frob_square import determinant
if not __debug__:raise RuntimeError("enable assertions")
T=nmod_mpoly_ctx.get(('x','c'),13)
x,c=T.gens();I=x**0;o=x*0
Y=x-1;U=x*Y
G=Y**26-1;E=x**12*Y**15;N=x*E
K=-sum(comb(13,k)//13*(-1)**(13-k)*x**(13+k)for k in range(1,13))

def columns(family,S):
 out=[]
 for f in family:
  m=(f%S).to_dict()
  out.append([sum((int(v)*c**j for (k,j),v in m.items() if k==i),o)
              for i in range(14,8,-1)])
 return out

def minors(A):
 g=o
 for rows in combinations(range(6),4):
  g=g.gcd(determinant([[r[i]for i in rows]for r in A]))
 return g


Q=(x-c)**2;S=(x**13-I/2)*Y*(x-c)
assert S**2-N*Q==Y**2*Q/4
H=columns([G,E,N,K*Y**2*Q],S)
assert minors(H)==(c-1)*(c+6)**13
R=Y*(U+c)**7
L=sum(comb(13,k)//13*c**(13-k)*U**k for k in range(1,13))
assert R**2-N*(U+c)==c**13*Y**2*(U+c)
J=columns([G,E,x**13*Y**2*(U+c),Y**2*(U+c)*L],R)
assert minors(J)==(c+3)*c**15
assert determinant([r[:4]for r in J]).subs({'c':2})==12
assert not any(p.subs({'c':10})for p in J[2])
J[2]=[p.derivative(1)for p in J[2]]
J=[[p.subs({'c':10}) for p in r]for r in J]
assert minors(J)==1
print("both parameter lines, v=2 and normalized v=1/4 checked")

