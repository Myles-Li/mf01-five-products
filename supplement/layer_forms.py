"""High coefficient necessary equations of weights 9,17,18,19,21,25.

The optional command line emits data for the modular exploration (four parameters).
No modular-only search is a certificate in characteristic zero.
"""
import sys
from math import comb
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,ctx
ctx.threads=1

def forms(a,b,prime=0):
    n=33-a-b
    names=tuple("q"+str(i+1) for i in range(n))
    R=nmod_mpoly_ctx.get(names,prime) if prime else fmpq_mpoly_ctx.get(names)
    q=(R.constant(1),)+R.gens()
    def cf(j):
        return (-1)**j*comb(b-1,j) if 0<=j<b else 0
    P=[sum(y*cf(k-i) for i,y in enumerate(q))*32/(32-k) for k in range(26)]
    def sqrtpart(poly,d):
        h=[poly[0]]
        for k in range(1,d+1):
            h.append((poly[k]-sum(h[i]*h[k-i] for i in range(1,k)))/2)
        return h
    S=sqrtpart(P,16)
    B=sqrtpart(S,8)
    def sqerr(h,f,k):
        return sum(h[i]*h[k-i] for i in range(max(0,k-len(h)+1),min(k+1,len(h))))-f[k]
    G=[sqerr(S,P,k) for k in range(20,26)]
    div=[]
    for k in range(6):
        div.append(G[k]-sum(B[j]*div[k-j] for j in range(1,k+1)))
    f={9:sqerr(B,S,9)}
    for j in [17,18,19]:f[j]=sqerr(S,P,j)
    f[21]=div[1]-B[1]*div[0]/2
    f[25]=div[5]
    return f

def output(a,p,path):
    f=forms(a,29-a,p)
    with open(path,'w',encoding='ascii') as stream:
        print(p,len(f),file=stream)
        for k,h in f.items():
            print(k,len(h),file=stream)
            for powers,c in h.to_dict().items():
                assert sum((i+1)*e for i,e in enumerate(powers))<=k
                print(*powers,int(c),file=stream)
if __name__=='__main__':
    output(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
