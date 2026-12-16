"""Endpoint and any-row tests. No division after specialization."""
from fixed_b168_extra import *
def allrows(B=1,extra=True,endpoint=True):
    R,F,(g,L,j,e,Q)=augmented(B)
    a,c,d,f,h,v,u=R.gens()
    H=[a**0,a,B*a*a,c,d,f,h]
    W=prod(H,H,6)+[v]
    b=root(root(W+[0*a]*2,8),8)
    q=[2*L[2]+((a/4)**2-b[2])*L[0],2*L[3]+2*(a/4)*L[2]-b[3]*L[0]]
    det=lambda i,k,l,r:l[i]*r[k]-l[k]*r[i]
    if extra:
        for i in (0,1):
            D=det(i,2,j,Q)
            X=det(i,2,j,e)
            Y=det(i,2,e,Q)
            F.append(D*D-4*X*Y)
            F.append(D*det(0,1,j,q)-4*X*det(0,1,e,q))
    if endpoint:
        F.append(g**13-sum(y**13*u**(19-i) for i,y in enumerate(W)))
    return F
if __name__=='__main__':
    F=allrows(endpoint=False)
    print([len(p)for p in F])
    write13('tmp/fullb.in',F,weights)
