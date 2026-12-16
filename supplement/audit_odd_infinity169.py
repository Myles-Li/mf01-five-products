"""Compare every odd tangent column to a second polynomial construction.
In reversed order P^13 = 1 mod x^26. Differentiate the powers
7,10,12 to recover root, fourth-root and division data in F_13.
"""
from agent_gate.infinite169 import gradient
if not __debug__:raise RuntimeError('assertions required')
(a,b,c,v),U,C,F18=gradient()
O=0*a;I=O+1
def mul(A,B,n=33):
    z=[O]*n
    for i,u in enumerate(A[:n]):
        if u:
            for j,w in enumerate(B[:n-i]):
                if w:z[i+j]=z[i+j]+u*w
    return z
def power(A,k,n):
    W=[I]
    for i in range(k):W=mul(W,A,n)
    return W
def diff(A,B):return [x-y for x,y in zip(A,B)]
def add(A,B):return [x+y for x,y in zip(A,B)]
P=[I,O,a,O,b,O,c]+[O]*26
S=power(P,7,17)
B=power(P,10,9)
J=diff(mul(B,B),S)
G=diff(mul(S,S),P)
assert not any(G[:17]+J[:9]) and G[18]==F18
inv=power(B,12,4)
L=mul(G[20:],inv,4)
E=diff(G[20:],mul(B,L))[4:]
assert not B[1] and not L[1]
assert C==[x[2]-B[2]*x[0] for x in (J[8:],E,mul(L,L))]
def col(i):
    p=[O]*i+[I]+[O]*(32-i)
    s=([O]*i+[7*x for x in power(P,6,17)])[:17]
    y=([O]*i+[10*x for x in power(P,9,9)])[:9]
    g=diff(mul([2*x for x in S],s),p)
    j=diff(mul([2*x for x in B],y),s)
    l=mul(diff(g[20:],mul(y,L)),inv,4)
    r=diff(g[20:],add(mul(y,L),mul(B,l)))[4:]
    q=mul([2*x for x in L],l)
    def pair(d,X):
        return [d[k]-B[k]*d[0]-y[k]*X[0] for k in (3,5)]
    jj,ee,qq=pair(j[8:],J[8:]),pair(r,E),pair(q,mul(L,L))
    # Storage order of the final pair is x^5, x^3 (descending offsets 3,5).
    return [j[9],g[17],g[19],l[1],r[1],jj[0],ee[0],qq[0],jj[1],ee[1],qq[1],l[3],y[3],y[5]]
V={k:col(k)for k in range(3,20,2)}
V[0]=[x+a*y+b*z+c*w for x,y,z,w in zip(*(V[i]for i in (13,15,17,19)))]
V[1]=[x+c*y for x,y in zip(V[0],V[19])]
assert V==U
print("All 11 x 14 entries agree over the polynomial ring, without specialization.")
