"""Even square, first-order odd coefficient projected against the common last gate."""
from flint import nmod_mat,nmod_poly,ctx,fmpq
from math import comb
from verify_square169_outer import outer
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
def check_symbolic():
 R,W,coeff,A,B,J,E,Q=outer(0,7)
 z,a,b,c,d,e,f,g,i,j,k,l,m,n,o=R.gens()
 even,W1,W2=W
 odd=W1+2*W2
 def at(P):return P.compose(*R.gens()[:-1],4*i)
 assert coeff(even,0)==-(4*i-o)*(12*i-7*o)/32
 assert coeff(W1,3)==-c*(4*i-5*o)*(4*i-o)/80
 assert coeff(odd,3)==-c*(4*i-o)*(20*i-17*o)/80
 assert at(coeff(even,0).derivative('o'))==-i/2
 assert at(coeff(even,2))==8*b*i**2-4*i*j
 assert at(coeff(odd,3).derivative('o'))==-3*c*i/5
 assert at(coeff(odd,5))==48*b*c*i**2/5-24*c*i*j/5
 # j,k=O(i); c,e,g,l,n are O(the odd scale).
 def minimum(f,q,r):
  for t in f.monoms():
   assert sum(t[h] for h in (8,9,10,14))>=q
   assert sum(t[h] for h in (3,5,7,11,13))>=r
 minimum(coeff(even,2),2,0)
 minimum(coeff(even,4),2,0)
 minimum(coeff(W1,5)-l*(4*i-o),2,1)
 minimum(coeff(odd,5),2,1)
 minimum(coeff(odd,7)-(8*j*l-4*n*o),2,1)
 print("even, odd and joint terms exact over Q")
def check_low():
 x=nmod_poly([0,1],13);M=x*x+1
 def col(f):return [int((f%M**7)[i])for i in [13,11,9,7,5]]
 e=[col(f)for f in [x**25,x**23,x**21,x**19,x**15+x**13,x**13,x**15+2*x**13]]
 assert e==[[1,7,8,9,9],[6,4,3,10,11],[2,7,7,8,2],[7,12,11,5,6],[7,5,4,4,5],[1,0,0,0,0],[8,5,4,4,5]]
 for idx,v,pair in [((0,1,4,5),(10,3,7,1),(5,2)),((0,1,2,6),(1,0,2,1),(3,5)),((0,1,2,3),(9,8,7,1),(1,7))]:
  A=nmod_mat([e[i]for i in idx],13).transpose()
  assert nmod_mat(A.tolist()[:3],13).rank()==3
  out=[int(q) for q in (A*nmod_mat(4,1,list(v),13)).entries()]
  assert out==[0,0,0,*pair] and (7*pair[0]-10*pair[1])%13
 print("collapsed endpoints: three kernels and last tests passed")
def check_units():
 d=nmod_poly([0,1],13)
 ev=[-sum(comb(13,r)//13*(-d)**(13-r)*comb(r+1,k)for r in range(1,6))for k in (6,5,4)]
 assert ev==[5*d**8,(3*d+4)*d**8,(4*d**2+2*d+10)*d**8]
 p=[sum(comb(12,r)*(-d)**(12-r)*comb(r+1,k)for r in range(6))for k in (6,5,4,3,2)]
 assert p==[d**7*f for f in (1,d+6,d**2+5*d+2,d**3+4*d**2+10*d+7,d**4+3*d**3+6*d**2+10*d+2)]
 b=p[1]*pow(5,-1,13)
 a=p[2]-4*b
 l=p[3]-4*b
 n=p[4]-5*b
 assert a==d**7*(d**2-d+5)
 assert a.gcd(l)==a.gcd((3*d+4)*l-10*n)==d**7
 print("arbitrary separated endpoints: odd, even remainders and two gcds passed")
if __name__=='__main__':
 from agent_gate.infinite169 import tail
 tail()
 check_symbolic();check_low();check_units()

