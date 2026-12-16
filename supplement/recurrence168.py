"""Reconstruct G/gamma downwards to its last coefficient, with a free seventh entry."""
from verify_ordinary27_zero import prod,conv,root
from quadratic168 import system,weights
from frob13 import write13
if not __debug__:raise RuntimeError('enable assertions')
def recover(W,S,C,L,m,relaxed=False):
    # Descending coefficients of A, S, F, L/gamma.  m=R5.
    C=C[:5]
    B=root(S,8)
    z=W[0]*0
    ell=m-conv(B,L,4)
    D=[z]+prod(B,L+[ell],12)
    Y=D[:7]+[z]
    def diff(i):
        return ((6-i)*W[i] if i<=7 else z)-conv(S,C,i)-sum(
            ((6+i-2*k)*W[k]*Y[i-k] for k in range(max(0,i-len(Y)+1),min(i,7)+1)),z)
    if not relaxed:
        for n in range(8):assert not diff(n),(n,diff(n))
    f7=diff(7)
    for i in range(8,14):
        Y.append(diff(i)/(i-7))
        assert not diff(i)
    # Real sequence Y + t y^7 W (mod y^14), t=R7. Missing at 14 is v*t
    fac=[(6+i-2*(i-14))*W[i-14] for i in range(14,21)]
    psi=-diff(14)/fac[0]
    f={i:diff(i)+fac[i-14]*psi for i in range(15,21)}
    if relaxed:f[7]=f7
    c=B[1]/2
    def project(V):
        return [V[7],V[8],V[10]-c*V[9]]
    a=project([x-y for x,y in zip(Y,D)])
    vct=project([z]*7+W)
    return f,psi,a,vct,Y
def check():
    R,W,S,C,F,j,e=system()
    a,b,c,s,d,r,h,u,g=R.gens();v=W[7]
    m=2*h-4*s*b-5*r*a/2
    L=[0*a,0*a,s,r-a*s/2]
    f,psi,A,V,Y=recover(W,S,C,L,m)
    print('psi',len(psi),psi.derivative('u'))
    for i,k in f.items():print(i,len(k),k.derivative('u'))
    return R,W,S,C,F,j,e,f,psi,A,V,Y
if __name__=='__main__':check()
