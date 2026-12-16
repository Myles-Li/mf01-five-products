"""Homogeneous first-order test at the finite centre."""
from syzygy12 import *
from truncated_basis import basis
def obstruction(G):
    T=G[0].context();a,b,e,c,v=T.gens()
    S=(0,1,2,4)
    def piece(f,s):return T.from_dict({m:q for m,q in f.to_dict().items()if weight(m,W)==s})
    H=[piece(h,low(h)) for h in G]
    U={i:T.from_dict({m:q for m,q in H[i].to_dict().items() if m[0]})//a for i in S}
    V={i:(H[i]-a*U[i])//c for i in S}
    def minor(i,j):return U[i]*V[j]-U[j]*V[i]
    def triple(i,j,k):return {i:minor(j,k),j:minor(k,i),k:minor(i,j)}
    I=[triple(*p) for p in combinations(S,3)]
    L=[sum(y*piece(G[x],low(G[x])+1) for x,y in r.items()) for r in I]
    return H,L,I
def dimensions(D=34):
    G=reduced(12)
    H,L,I=obstruction(G)
    return basis(H+L,W,D,(4,3,2,1,0),103,False,25,laststep=False,audit=False)
if __name__=='__main__':print(dimensions(42))
