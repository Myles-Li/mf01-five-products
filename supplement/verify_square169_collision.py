"""Local check at the two colliding roots of the infinity square for 169."""
from fractions import Fraction
from math import comb
from flint import nmod_poly, nmod_mat, ctx
from verify_square169_outer import outer
if not __debug__: raise RuntimeError('enable assertions')
ctx.threads=1

def check_root():
 b=[Fraction(1)]
 for j in range(1,8): b.append(b[-1]*Fraction(2*j-15,2*j))
 def residue(x): return x.numerator*pow(x.denominator,-1,169)%169
 e=[(-1)**j*comb(13,j)-sum(b[t]*b[j-t] for t in range(8) if 0<=j-t<=7) for j in range(15)]
 assert e[:8]==[0]*8 and [residue(h) for h in e[8:]]==[104,130,117,91,13,168,0]
 assert all(residue(h)%13==0 for h in b[1:])
 x=nmod_poly([0,1],13); y=x*x-1; one=x**0; zero=0*x
 def rows(cols,powers):
  return [[int(q[h]) for q in cols] for h in powers]
 coord=[x,-one,2*y,2*x*y,2*x*x*y,x**5,x**6]
 assert nmod_mat(rows(coord,range(7)),13).rank()==7
 f=[2*y**7*x**j for j in range(17)]+[-x**5*y**13,-x**6*y**13,-x**13]+[zero]*4
 w=[x**j for j in range(17)]+[zero]*3+[7*x*y**6,y**7,x*y**7,x*x*y**7]
 assert nmod_mat(rows(f,range(13,33))+rows(w,range(13,17)),13).rank()==24
 cols=[q%y**7 for q in (x*y**6,x*y**5,x**13*y,x**13)]
 A=rows(cols,[13,11,9,7,5,3])
 assert A==[[1,0,6,1],[7,1,5,0],[2,8,9,0],[6,10,4,0],[2,3,8,0],[7,5,6,0]]
 assert nmod_mat([[r[i]for i in (0,2,3)]for r in A[:3]],13).rank()==3
 v=nmod_mat(4,1,[10,2,9,1],13)
 assert [int(a)for a in (nmod_mat(A,13)*v).entries()]==[0,0,0,12,7,4]
 assert rows([y**6],[12,10])==[[1],[7]] and (7*12-2*7)%13==5
 print("coordinates, 24 equations, binomial errors, kernels and obstruction verified")

def check_gate():
 R,(p,q,r),coeff,*_=outer(0,7)
 z,a,b,c,d,e,f,g,i,j,k,l,m,n,o=R.gens()
 def at(x,w):return x.compose(*R.gens()[:-1],w)
 assert coeff(p,0)==-(4*i-o)*(12*i-7*o)/32
 assert coeff(q,3)==-c*(4*i-5*o)*(4*i-o)/80
 assert coeff(q+2*r,3)==-c*(4*i-o)*(20*i-17*o)/80
 assert at(coeff(q+2*r,3),12*i/7)==c*i**2*64/245
 for expr in [coeff(q,5)-(4*i-o)*l,coeff(q+2*r,5),coeff(q+2*r,7)-(8*j*l-4*n*o)]:
  assert not expr.subs({'c':0,'e':0,'g':0})
 for expr,deg in [(p,0),(q+2*r,3)]:
  t=at(expr,4*i+(16*b*i-8*j)*z**2)
  assert not coeff(t,deg) and not coeff(t,deg+2)
 print("last gate: second root, cancellation and first nonzero odd restriction checked")
if __name__=='__main__': check_root(); check_gate()
