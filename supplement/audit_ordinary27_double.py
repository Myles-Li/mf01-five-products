"""Check the double-zero columns by direct symbolic expansion."""
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError("enable assertions")
def audit():
 T=nmod_mpoly_ctx.get(('y','r','v','a','b','c','d','e','f','g','h'),13)
 y,r,v,*B=T.gens()
 B=[y**0]+B
 C=B[1]/2;p=(B[2]-C*C)/2;t=(B[3]-2*C*p)/2
 M=1+C*y+p*y**2+t*y**3
 Bhat=sum(u*y**i for i,u in enumerate(B))
 def cf(P,i):return P//y**i%y
 assert not (M**2-Bhat)%y**4
 # v is the eighth coefficient of G. The free multiple of B is fixed by v.
 G=y*Bhat*(r*M+(v-r*cf(Bhat*M,4))*y**4)
 assert cf(G,1)==r and cf(G,2)==3*B[1]*r/2
 assert cf(G,3)==r*(B[2]+C*B[1]+p)
 assert cf(G,4)==r*(B[3]+C*B[2]+p*B[1]+t)
 assert cf(G,5)==v
 U=sum((1-Bhat)**j for j in range(6))
 assert not cf(G*U,6)
 h=Bhat**2;W=h*h
 # f has inhomogeneous part times the constant gamma; check G-dependent part.
 F=sum((7+2*i-3*j)*cf(G,j)*cf(h,i-j)*y**i for i in range(1,7)for j in range(1,i+1))
 assert not (h*F+(6*W-y*W.derivative(0))*G+W*y*G.derivative(0))%y**7
 print('Quartic projection, triangular coefficients and reversed derivative OK.')
if __name__=='__main__':audit()
