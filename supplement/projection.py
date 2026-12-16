"""Small projection tests. Modular-only output is exploratory."""
from math import comb
from flint import nmod_mpoly_ctx,fmpq_mpoly_ctx,ctx
ctx.threads=1

def build(a,b,p=0,delta=False):
    assert a+b==30
    R=(nmod_mpoly_ctx.get(('v','u','t'),p) if p else fmpq_mpoly_ctx.get(('v','u','t')))
    v,u,t=R.gens()
    def binom(i):
        return (-1)**i*comb(b-1,i) if 0<=i<b else 0
    q=[R.constant(1),t,u,v]
    if delta:
        # v denotes a nonzero constant multiple of P(1)-P(0)
        q[-1] = v - (a*u)/30 - (a*(a+1)*t)/(30*31) - R.constant(a*(a+1)*(a+2))/(30*31*32)
    A=[sum(q[i]*binom(k-i) for i in range(4))*32/(32-k) for k in range(22)]
    def frac(d,n):
        s=[A[0]]
        for k in range(1,n+1):
            s.append(sum((j*(d+1)-k*d)*A[j]*s[k-j] for j in range(1,k+1))/(d*k))
        return s
    s=frac(2,21)
    return [frac(4,9)[9],s[17],s[18],s[19],s[21]+s[1]*s[20]/4]

def run(a,p=1000003,delta=False):
    from time import perf_counter
    start=perf_counter()
    def status(*args):print(round(perf_counter()-start,3),*args,flush=True)
    f,*rest = build(a,30-a,p,delta)
    idx=int(delta)*2
    def r(x,y,i):
        return x.resultant(y,i)
    G=[r(f,g,idx) for g in rest]
    status("projected",[(g.degrees(),len(g)) for g in G])
    A=r(G[0],G[1],1)
    status("A",A.degrees(),len(A))
    B=r(G[2],G[3],1)
    status("B",B.degrees(),len(B))
    h=A.gcd(B)
    status("gcd",h.degrees(),[(str(z)[:130],m) for z,m in h.factor()[1]][:14])
    return h
if __name__=="__main__":
    run(15)
