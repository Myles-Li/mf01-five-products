"""Symmetric orders >=13,13. Exact Taylor data in the balanced part."""
from math import comb
import flint as fl
fl.ctx.threads=1

def high():
    R=fl.fmpq_mpoly_ctx.get(('A','B','C','D','E','F','g'))
    a,b,c,d,e,f,g=R.gens()
    one=R.constant(1)
    def H(i,m):
        return (-1)**i*comb(m,i) if 0<=i<=m else 0
    p=[]
    for k in range(16):
        p.append(one*H(k,16)+a*H(k-1,15)+b*H(k-2,14)+c*H(k-3,13))
        p.append(d*H(k,15)+e*H(k-1,14)+f*H(k-2,13)+g*H(k-3,12)*25/(31-2*k))
    def sqrtpart(h,n):
        ans=[one]
        for k in range(1,n+1):
            ans.append((h[k]-sum(ans[i]*ans[k-i] for i in range(1,k)))/2)
        return ans
    def res(h,p,k):
        return sum(h[i]*h[k-i] for i in range(k-len(h)+1,len(h)))-p[k]
    s=sqrtpart(p,16)
    B=sqrtpart(s,8)
    G=[res(s,p,k) for k in range(20,26)]
    div=[]
    for i in range(6):
        div.append(G[i]-sum(B[j]*div[i-j] for j in range(1,i+1)))
    gap=[res(B,s,9),*[res(s,p,k) for k in (17,18,19)],div[1]-B[1]*div[0]/2,div[5]]
    return R,p,gap

if __name__=='__main__':
    R,P,F=high()
    for y in F:
        print(len(y),y.degrees(),min(sum(v) for v in y.monoms()),str(y)[:70])
