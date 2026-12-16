"""Independent check of the low-weight recurrence and the normalized last gate."""
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError("enable assertions")
def identity():
 T=nmod_mpoly_ctx.get(('y','u')+tuple('b%d'%i for i in range(1,9))+tuple('v%d'%i for i in range(1,8))+('h9','h10'),13)
 y,u,*rest=T.gens()
 b=rest[:8];v=rest[8:15];h9,h10=rest[-2:]
 r,s,t,l=v[:4]
 def c(f,j):return (f//y**j)%y
 B=1+sum(x*y**i for i,x in enumerate(b,1))
 H=(B**2)%y**9+h9*y**9+h10*y**10
 W=(H**2)%y**11
 C=b[0]/2
 L=r+C*r*y+s*y**2+t*y**3
 R0=(y*B*(L+l*y**4))%y**7
 assert c(R0,2)==3*c(H,1)*r/4
 assert not c(R0-y*B*(L+l*y**4),6)
 # Adding u*y^7*W leaves the reversed differential expression invariant.
 def O(R):return (6*W-y*W.derivative(0))*(1-R)-W*y*R.derivative(0)
 shift=u*y**7*W
 assert O(shift)==O(0*y)
 R=R0+sum(v[i-8+4]*y**i for i in range(8,11))
 for i in range(8,11):
  M=(6-i)*c(W,i)+sum((7+i-2*j)*c(W,i-j)*c(R,j) for j in range(1,i))
  assert (M-c(O(R),i))/(i-7)==c(R,i)
 def piG(A):
  F=A-y*B*(L+l*y**4)
  return [c(F,7),c(F,8),c(F,10)-C*c(F,9)]
 p=piG(R);q=piG(R+shift)
 w=[1,c(W,1),c(W,3)-C*c(W,2)]
 assert all(a+u*b==d for a,b,d in zip(p,w,q))
 print('Reversed recurrence and the projected shift checked symbolically over F13.')
def normalize():
 T=nmod_mpoly_ctx.get(('g','w','j','e','q','j2','e2','q2','b'),13)
 g,w,j,e,q,j2,e2,q2,b=T.gens()
 # g=gamma, e and q are the normalized coordinates, b is the shift multiplier.
 def f(j,e,q):return 4*w*w*j-4*g*w*e+g*g*q
 assert f(j2,e2,q2)-b*f(j,e,q)==f(j2-b*j,e2-b*e,q2-b*q)
 # For q_1=q_2=0, substitute w=gamma*e/j into the third row and cancel gamma^2.
 assert 4*(g*e)**2*j2-4*g*(g*e)*e2*j+g*g*q2*j*j==g*g*(4*e**2*j2-4*e*e2*j+q2*j*j)
 print('Last-gate row transformation and substitution checked.')
if __name__=='__main__':
 identity()
 normalize()
