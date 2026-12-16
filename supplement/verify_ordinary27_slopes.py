"""Universal coefficient checks for W, and for an independent L. Characteristic 13."""
from verify_ordinary27_zero import root,prod,conv,nmod_mpoly_ctx
if not __debug__:raise RuntimeError("enable assertions")

def check():
 T=nmod_mpoly_ctx.get(tuple("abcdefhjl"),13)
 a,b,c,d,e,f,h,j,l=T.gens()
 W=[a**0]+list(T.gens())
 C=root(root(W,10),9)
 V=[W[0]]
 for _ in range(5):V=prod(V,W,10)
 O=0*a
 M=prod(V,[O,O+6,a],10)
 Y=prod(W,[M[i]/(7-i) if i!=7 else O for i in range(11)],10)
 A=[]
 for i in range(7):A.append(Y[i]-conv(C,A,i))
 R=[Y[i]-conv(C,A[:6],i)for i in range(11)]
 cb=C[1]/2
 u=R[8]-a*R[7];v=R[10]-cb*R[9]-(c-cb*b)*R[7]
 F=-2*C[9]
 D6=A[6];D7=M[7];th=F.derivative(5)
 assert th==10*a**3+3*a*b+2*c
 chi=2*a*a+11*b
 P=9*a**4+a*a*b+2*a*c+11*b*b+9*d
 assert u==(2*a*a-b)*D6+11*a*D7+th*P
 assert v-chi*u==8*F+(2*a**4+a*a*b+7*a*c+2*b*b+d)*D6+(3*a**3+6*a*b+8*c)*D7+(11*a*a+9*b)*h+8*a*j+11*l
 p=(C[2]-cb*cb)/2
 H=C[3]/2-cb*p
 delta=p-cb*cb
 m=H-cb*p+(a-cb)*delta
 N=delta*H-(cb*p*p+C[5]-cb*C[4])/2
 assert m==c-cb*b+2*th
 assert N==D6+(chi-delta)*th
 assert A[3]==p and A[4]==H-2*th
 assert delta==11*a*a+5*b
 assert a-cb==cb/2
 print("W_1 through W_9 independent, two projected slopes and both normalizations OK")
def rows():
 from ordinary27_five import rows as matrix
 T=nmod_mpoly_ctx.get(tuple("ZrtPlABFHKjnme"),13)
 Z,r,t,P,L,A,B,F,H,K,j,n,m,e=T.gens()
 f=t*P*r+Z*F
 h=-2*t*e+L*f+Z*H
 U=-2*t*r+Z*B
 # Input only uses N times r. Use a temporary scalar N and substitute Nr below.
 g1,g2,g3,rel,h1,h2,h3=matrix(r,Z*A,U,t*L,(j,n,m),(e,f,h),Z)
 g3[2]-=Z*K
 h3[4]-=2*Z*K
 b=m+2*t*j+L*n/2
 l=3*L*P/2
 g=[x+2*t*y+L*z/2 for x,y,z in zip(g3,g1,g2)]
 hrow=[x+2*t*y+L*z/2-l*w for x,y,z,w in zip(h3,h1,h2,g2)]
 assert g==[b,-l*t*r+Z*(-H-3*L*F/2),Z*(-K+2*t*A+L*B/2),Z*U,0]
 assert hrow==[-l*n,(b+l*t*P)*r+Z*(-A*n+l*F),Z*(-2*H-3*L*F-l*B),2*Z*f,Z*(-2*K+4*t*A+L*B)]
 row=[x*l*n+y*b for x,y in zip(g,hrow)]
 assert not row[0] and not (row[1]-r*(b*(b+l*t*P)-l*l*t*n))%Z
 assert all(not x%Z for x in row[2:])
 print("Exact row operations and elimination of w OK")
if __name__=="__main__":
 check()
 rows()

