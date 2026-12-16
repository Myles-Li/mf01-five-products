"""Weight-7 target for a single determinant with q split into two columns."""
from gate7 import gate,wt
from verify_ordinary27_zero import data_gen,root
from flint import nmod_mpoly_ctx
from frob_square import determinant

def matrix(J,E,U,V,r,s):
    O=r*0
    return [[j,-4*h,u,v]for j,h,u,v in zip(J,E,U,V,strict=True)]+[[O,O,s,-r]]

def make():
    T,F,L,J,E,q,P=data_gen(1)
    G=gate()
    B=root(root(P,16),8)
    c=B[1]/2
    r,s,t=L[0],L[2],L[3]
    assert F[21]==L[1]-c*r
    U=[2*s-r*(B[2]-c*c),2*t+2*c*s-r*B[3],-2*c*c*t-r*(B[5]-c*B[4])]
    V=[r*0,r*0,2*t-c*s]
    for v,u,h in zip(V,U,q,strict=True):
        assert not (h-r*u-s*v)%F[21]
    M=matrix(J,E,U,V,r,s)
    for row,i in zip(M,(10,11,13,10),strict=True):
        for f,j in zip(row,(0,-16,-12,-10),strict=True):
            assert all(sum(x*y for x,y in zip(wt,m,strict=True))==i-j for m in f.monoms())
    return T,F,G[2],G[3],M

def check():
    K=nmod_mpoly_ctx.get(('a','b','c','d','e','f','g','h','i','r','s'),13)
    a,b,c,d,e,f,g,h,i,r,s=K.gens()
    J=[a,b,c];E=[d,e,f];U=[g,h,i];V=[0*a,0*a,a+b]
    M=matrix(J,E,U,V,r,s)
    D=determinant([[j,-4*e,r*u+s*v]for j,e,u,v in zip(J,E,U,V,strict=True)])
    assert determinant(M)==-D
    T,F,H,theta,A=make()
    print('coefficients per position',[[len(p)for p in row]for row in A])
    print('nonzero terms',sum(len(p)for row in A for p in row))
if __name__=='__main__':check()
