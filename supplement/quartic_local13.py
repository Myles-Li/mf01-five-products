"""Local equations in the chart S15=1, S14=2r."""
from flint import nmod_mpoly_ctx,nmod_mat
from frob_square import conv,product_poly,quad_obst,determinant,parallel
from math import comb

def quartic_lead():
    T=nmod_mpoly_ctx.get(('a','b','c'),13);a,b,c=T.gens();I=0*a+1
    R=[I,4*a,6*a*a,4*a**3+b,a**4+a*b+c]
    S=[I]
    for i in range(1,16):S.append(((R[i] if i<5 else 0)-conv(S,S,i))/2)
    return T,S,product_poly(S,S)

def chart(K=12,w=3):
    T=nmod_mpoly_ctx.get(('r','d'),13);r,d=T.gens();o=0*r;I=o+1
    def cut(f,k):
        return T.from_dict({m:v for m,v in f.to_dict().items()if w*m[0]+m[1]<=k})
    ids=list(range(11))+[12,13]
    def F(S):
        A=[I]+[r**i*S[15-i]for i in range(9)]
        B=[I]
        for i in range(1,9):B.append(cut((A[i]-conv(B,B,i))/2,K+2*w))
        Q=cut(conv(B,B,9)-A[9],K+2*w)
        assert not Q%(r*r)
        return [Q//(r*r)]+[cut(conv(S,S,i),K)for i in range(14,26)]
    S=[o]*11+[o,o,I,2*I,I,r]
    assert not any(f(0,0)for f in F(S))
    M=[]
    for j in ids:
        A=S[:];A[j]+=d
        M.append([int(f[0,1])for f in F(A)])
    N=nmod_mat(M,13).inv()
    S[11]=d
    for k in range(1,K+1):
        R=F(S)
        for j,i in enumerate(ids):
            S[i]-=sum(f*int(N[t,j])for t,f in enumerate(R))
            S[i]=cut(S[i],k)
    assert not any(F(S))
    G=[cut(conv(S,S,i),K)for i in range(13)]
    return T,S,G
if __name__=="__main__":
    T,S,G=chart(12)
    for j in range(12,6,-1):print(j,G[j])
