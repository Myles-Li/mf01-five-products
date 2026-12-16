"""Universal degree-two quotient chart, before endpoint linkage."""
from flint import nmod_mpoly_ctx,ctx
from frob13 import write13
from verify_ordinary27_zero import prod,conv,root
ctx.threads=1
if not __debug__:raise RuntimeError('enable assertions')
weights=(1,2,3,3,4,4,5,13,19)
def system():
    R=nmod_mpoly_ctx.get(tuple('abcsdrfug'),13)
    a,b,c,s,d,r,f,u,g=R.gens()
    I=a**0;O=0*a
    B7=a/2;B6=(b-B7**2)/2;B5=c/2-B7*B6
    m=(4*f-8*s*b-5*r*a)/2
    l=(B5-2*B7*B6+B7**3)*s+(B6-B7**2)*r+B7*m
    h6=(10*s*c+7*r*b+4*m*a+l)/6
    h=[I,a,b,c,d,f,h6,O]
    T=[O,O,O,s,r,m,l]
    C=[2*(3-i)*h[i]+sum(((7+2*i-3*j)*T[j]*h[i-j]for j in range(3,i+1)),O)for i in range(7)]
    assert C[5]==C[6]==0
    def missing(h):
        W=prod(h,h,7)
        V=[I]
        for _ in range(5):V=prod(V,W,7)
        return conv(V,C[:5],7)
    h[7]=-missing(h)/8
    assert not missing(h)
    W=prod(h,h,7)
    P=W+[O]*5+[-u*q for q in W]+[O]*12
    P[19]-=g
    S=root(P,16);B=root(S,8)
    assert S[:8]==h and B[1:4]==[B7,B6,B5]
    G=[conv(S,S,i)-P[i]for i in range(30)]
    L=[O,O,g*s,g*(r-B7*s)]
    E=[G[i+20]-conv(B,L,i)for i in range(10)]
    F={9:conv(B,B,9)-S[9],17:G[17],18:G[18],19:G[19],20:G[20],21:G[21],
       22:G[22]-g*s,23:G[23]-g*r,24:G[24]-g*m,25:G[25]-g*l}
    assert F[25]-B7*F[24]==E[5]-B7*E[4]
    J=[conv(B,B,i)-S[i]for i in (10,11,12,13)]
    j=[J[0],J[1],J[3]-B7*J[2]/2]
    ep=[E[i+4]-E[4]*B[i]for i in range(6)]
    e=[ep[2],ep[3],ep[5]-B7*ep[4]/2]
    return R,W,S,C,F,j,e
if __name__=='__main__':
    R,W,S,C,F,j,e=system()
    print('v',W[7])
    print('f9',F[9])
    for i,k in F.items():print(i,len(k),k.degrees())
    write13('tmp/q168.in',list(F.values()),weights)
