"""The fourth-order jet at A=0 for the balanced pair.
Laurent variable b with formal inverse i, and C,D truncated at order 4.
"""
from hard_family import high
from flint import fmpq_mpoly_ctx,fmpq,ctx
ctx.threads=1
def verify():
    R,P,H=high()
    T=fmpq_mpoly_ctx.get(('b','i','c','d'))
    b,i,c,d=T.gens()
    zero=b*0
    def tr(h,k=4):
        V={}
        for (r,s,p,q),v in h.to_dict().items():
            if p+q>k:continue
            m=(max(r-s,0),max(s-r,0),p,q)
            V[m]=V.get(m,0)+v
        return T.from_dict(V)
    vals=[zero,b,c,d,zero,zero,zero]
    def value(h,k=4):
        H0=R.from_dict({m:v for m,v in h.to_dict().items() if not m[6] and sum(m)-m[1]<=k})
        return tr(H0.compose(*vals),k)
    for k in range(1,5):
        e,f,g=[value(H[r],k) for r in (0,2,3)]
        corr=-tr(e*i*8/3)
        vals[0]+=tr(f*i**4*128/35)
        vals[5]+=corr
        vals[4]+=tr((g-corr*b**3*35/16)*i**4*128/35)
        assert all(not value(H[r],k) for r in (0,2,3))
    assert tr(vals[0],1)==8*c*i/7 and tr(vals[5],1)==7*d*b/8
    relation=d**3+192*i**2*c**2*d/49+3840*i**3*c**3*d/343
    for h in H:
        r=value(h)
        u=T.from_dict({m[:3]+(0,):v for m,v in r.to_dict().items() if m[3]==3})
        assert not tr(r-u*relation)
    # Compute the last columns in first-order arithmetic.
    Q=[value(h,1) for h in P]
    def root(Y,n):
        U=[Y[0]]
        for k in range(1,n+1):U.append(tr((Y[k]-sum(U[j]*U[k-j]for j in range(1,k)))/2,1))
        return U
    S=root(Q,16); B=root(S,8)
    def sq(V,k):return tr(sum(V[j]*V[k-j]for j in range(max(0,k+1-len(V)),min(k+1,len(V)))),1)
    G={k:sq(S,k)-Q[k]for k in range(17,30)}
    J={k:sq(B,k)-S[k]for k in range(9,14)}
    L=[]
    for k in range(4):L.append(tr(G[20+k]-sum(L[j]*B[k-j]for j in range(k)),1))
    E={k:tr(G[k]-sum(L[j]*B[k-20-j] for j in range(max(0,k-28),4)),1)for k in range(24,30)}
    def proj(U,k):
        V=[tr(U[k+j]-U[k]*B[j],1)for j in range(6)]
        return [V[2],V[3],tr(V[5]-B[1]*V[4]/2,1)]
    j=[J[10],J[11],tr(J[13]-B[1]*J[12]/2,1)]
    e=proj(E,24);l=proj({k:sq(L,k) for k in range(6)},0)
    assert all(not h for h in [*j,*e,*l])
    print('Laurent jet: six forms and three order-two columns verified',flush=True)
    return vals
if __name__=='__main__':verify()
