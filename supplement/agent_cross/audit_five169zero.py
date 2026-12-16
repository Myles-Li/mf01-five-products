"""Independent checks for the two zero-constant square charts."""
from audit_five169 import *
from flint import nmod_mat
def simple_zero():
 D=y*y+A*y+B
 F=-y*D**2/2+3*Z*((D**2-B**2)//y)
 T=2*(y*y+Z)**7*F
 P=T+y**13*(y*y+Z)*D**2
 for j in range(14,26):assert not coeff(P,j)%(Z**2)
 lo=T%(y**13)
 assert lo%(Z**3)==(-21*B**2*y**11+42*A*B*y**12)*Z**2
 print('square zero constant: coefficients through order two OK')

def quad_zero():
 P=y**30+4*A*y**29+6*A**2*y**28+(4*A**3+B)*y**27+(A**4+A*B+g)*y**26
 S,_=square_root(P,15)
 h=coeff(S*S,14);k=coeff(S*S,12)
 assert h==A**13*B+11*B**4*g+8*g**4
 assert k==12*B**2*(B**4+4*g**3)
 h,k=h.subs({'A':1}),k.subs({'A':1})
 assert h.resultant(k,3)==B**11*(B-4)**13
 assert h.derivative(3).subs({'B':4,'g':3})==1
 p=2-7*A
 t=(1-8*A**2-7*A*p)/7
 Q=(y*y+A*y+t)**7*(y+p)
 assert coeff(Q,14)==2 and coeff(Q,13)==1
 b=2*coeff(Q,12);c=2*(coeff(Q,11)-6*b)
 assert b.subs({'A':0})==4 and c.subs({'A':0})==3 and b.derivative(1).subs({'A':0})==7
 print('quartic H14,H12 resultant and nilpotent branch OK')
def quartic_second():
 # Here Z=rho has weight 3, A=d has weight 1.
 def at(P,j):
  return T.from_dict({m:c for m,c in P.to_dict().items()if 3*m[4]+m[1]==j})
 def cut(P,j):
  return T.from_dict({m:c for m,c in P.to_dict().items()if 3*m[4]+m[1]<=j})
 def scaled(P):
  H=sum(coeff(P,j)*y**j*Z**(15-j)for j in range(7,16))+y**16
  # Binomial 1/2 equals 7 modulo 13 for the first 10 coefficients.
  q=I
  for k in range(7):
   q=cut(q*H,17)
   q=T.from_dict({m:c for m,c in q.to_dict().items()if m[0]>=16*(k+1)-9})
  f=-2*coeff(q,7*16-9)
  assert not f%(Z**2)
  j2=cut(P*P,11)
  return [f//(Z*Z)]+[coeff(j2,k) for k in range(14,26)]
 P0=y**15+2*y**14+y**13
 idx=[13,12]+list(range(10,-1,-1))
 J=nmod_mat([[int(at(f,1)[(0,1,0,0,0)])for f in scaled(P0+A*y**k)]for k in idx],13).transpose()
 assert J.det()
 J=J.inv()
 Q=P0+Z*y**16+A*y**11
 for j in range(1,12):
  v=[at(f,j)for f in scaled(Q)]
  Q-=sum(y**k*sum(int(J[i,n])*u for n,u in enumerate(v))for i,k in enumerate(idx))
 assert not any(cut(f,11)for f in scaled(Q))
 targets=[A**2,11*Z*A**2+8*A**5,3*Z**2*A**2+Z*A**5,9*Z**3*A**2+12*Z**2*A**5+12*Z*A**8+2*A**11]
 Q2=Q*Q
 for j,target in enumerate(targets,9):
  assert cut(coeff(Q2,j),2+3*(j-9))==target
 print('quartic second scaling: independently recovered weights 2,5,8,11')
if __name__=='__main__':
 simple_zero();quad_zero();quartic_second()
