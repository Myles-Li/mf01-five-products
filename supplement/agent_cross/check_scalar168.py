"""Check two limits of the simplified scalar implications. Pure Python, F_13.
The optional --fixed reads the existing small fixed-b input, without regeneration.
"""
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Please enable assertions")
BASE = Path(__file__).resolve().parents[1]
p = 13

# Descending coefficients throughout.
def cv(A, B, j):
    return sum(x * B[j-i] for i,x in enumerate(A) if 0 <= j-i < len(B)) % p

def root(A, d):
    assert A[0] == 1
    H = [1]
    for i in range(1,d+1):
        H.append((A[i]-cv(H,H,i))*7 % p)
    return H

def check(P):
    assert len(P)==33
    S = root(P,16)
    B = root(S,8)
    beta = 7*B[1] % p
    J = [(cv(B,B,i)-S[i]) % p for i in range(17)]
    G = [(cv(S,S,i)-P[i]) % p for i in range(33)]
    assert not any(J[:10]+G[:20])
    L = []
    for i in range(4):
        L.append((G[20+i]-cv(B,L,i)) % p)
    E = [(G[24+i]-cv(B,L,4+i)) % p for i in range(9)]
    assert not (L[1]-beta*L[0])%p and not (E[1]-B[1]*E[0])%p
    def proj(A):
        R = [(x-A[0]*b) % p for x,b in zip(A,B)]
        assert not (R[0] or R[1])
        return (R[2],R[3],(R[5]-beta*R[4])%p)
    j = proj(J[8:])
    e = proj(E)
    Q = proj([cv(L,L,i) for i in range(9)])
    q = ((2*L[2]+(beta**2-B[2])*L[0])%p, (2*L[3]+2*beta*L[2]-B[3]*L[0])%p)
    assert Q[:2]==tuple(L[0]*x % p for x in q)
    def br(A,B):
        return (A[0]*B[1]-A[1]*B[0])%p
    X,Y,D = br(j,e),br(e,q),br(j,q)
    T = (X*Q[2]+L[0]*(Y*j[2]-D*e[2]))%p
    Z = (L[0]*D**2-4*X*Y)%p
    roots = [w for w in range(p) if all((4*w*w*r-4*w*s+t)%p==0 for r,s,t in zip(j,e,Q))]
    print(f"L={L}, j={j}, e={e}, Q={Q}, q={q}, X,Y,D={X,Y,D}, T,Z={T,Z}, roots={roots}")
    return T,Z,roots

P = [0]*33
P[0],P[10],P[20],P[22],P[27] = 1,-2,1,-1,-1
assert check(P)==(0,8,[0])

def read_matrices(b):
    data = (BASE/"scalar168"/f"sm{b}.out").read_text().splitlines()
    d,tag,n = map(int,data[0].split())
    rows = [tuple(map(int,r.split())) for r in data[1:]]
    assert tag==b and d==162 and len(rows)==6*n and all(len(row)==n for row in rows)
    return [rows[i:i+n] for i in range(0,6*n,n)]

def left(v,M):
    return tuple(sum(a*b for a,b in zip(v,c))%p for c in zip(*M))
C,D,*_ = read_matrices(4)
v = (0,3,2,1,3,-1)
CD = left(left(v,C),D)
DC = left(left(v,D),C)
assert tuple((i-j)%p for i,j in zip(CD,DC)) == (1,0,0,0,0,0)
X = 6,6,7,8,10,1
mats = read_matrices(10)
assert mats[-1]==[(0,11),(0,1)]
assert all(A==[(0,11*x%p),(0,x)] for A,x in zip(mats,X))
c,d,f,h,v,u = X
a,b = 1,10
t = [1,a,b,c,d,f,h]
W = [cv(t,t,i) for i in range(7)] + [v]
P = W+[0]*5+[-u*w for w in W]+[0]*12
H = root(P,16)
gamma = (P[19]-cv(H,H,19))%p
P[19] -= gamma
assert check(P)==(0,0,[9])
end = sum(pow(w,13,p)*pow(u,19-i,p) for i,w in enumerate(W)) % p
assert (pow(gamma,13,p),end)==(3,2)
print(f"W={W}, gamma^13={pow(gamma,13,p)}, endpoint={end}")
if "--fixed" in argv:
    def read_polys(path):
        with (BASE/"tmp"/"nonpar"/path).open() as fh:
            char,n = map(int,next(fh).split())
            assert char==13
            for _ in range(n):
                degree,size = map(int,next(fh).split())
                total = 0
                for _ in range(size):
                    *m,t = map(int,next(fh).split())
                    assert len(m)==6 and 0<t<13
                    for x,r in zip(X,m):
                        t = t*pow(x,r,p)%p
                    total += t
                yield degree,total%p
            assert not fh.read().strip()
    eq = list(read_polys("sm10.in"))
    goal = list(read_polys("sm10goal.in"))
    assert len(eq)==17 and all(y==0 for _,y in eq)
    assert goal==[(104,pow(v*gamma,4,p))]
    print(f"fixed b=10 field values of 17 rows={eq}, target={goal}")

