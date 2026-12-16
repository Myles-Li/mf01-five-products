"""The universal high rows and determinant and resultant. a homogenizes b=B*a^2."""
from columns168 import nmod_mpoly_ctx,prod,root,conv,write13
from lastgate import forms
import subprocess
weights=(1,3,4,5,6,7,13)
def fixed(B=1):
 R=nmod_mpoly_ctx.get(tuple('acdfhvu'),13)
 a,c,d,f,h,v,u=R.gens();b=B*a*a
 X=[a**0,a,b,c,d,f,h]; W=prod(X,X,6)+[v]
 P=W+[0*a]*5+[-u*x for x in W]+[0*a]*12
 F,L,j,e,Q=forms(P)
 g=-F.pop(19);beta=a/4
 T=root(root(P,16),8)
 q=[2*L[2]+(beta**2-T[2])*L[0],2*L[3]+2*beta*L[2]-T[3]*L[0]]
 assert not (Q[0]-q[0]*L[0])%F[21]
 assert not (Q[1]-q[1]*L[0])%F[21]
 br=lambda x,y:x[0]*y[1]-x[1]*y[0]
 X=br(j,e);Y=br(e,q);D=br(j,q)
 Z=L[0]*D**2-4*X*Y
 Det=X*Q[2]+L[0]*(Y*j[2]-D*e[2])
 return R,[*F.values(),Det,Z],(g,L,j,e,Q)
if __name__=='__main__':
 R,A,_=fixed()
 print([len(p)for p in A])
 write13("tmp/fixb1.in",A,weights)

