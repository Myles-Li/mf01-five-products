"""Final scalar checks on matrices over F13. Standard library only."""
from pathlib import Path
from itertools import permutations
def matrices(k):
    p=Path(__file__).resolve().parent/f'sm{k}.out'
    lines=[list(map(int,x.split()))for x in p.read_text().splitlines()]
    d,b,n=lines[0]
    assert (d,b,n)==(162,k,{4:6,10:2}[k])
    assert len(lines)==1+6*n and all(len(x)==n for x in lines[1:])
    return [lines[i:i+n]for i in range(1,6*n,n)]
def comm(X,Y):
    n=len(X)
    return [[sum(X[i][l]*Y[l][j]-Y[i][l]*X[l][j]for l in range(n))%13
             for j in range(n)]for i in range(n)]
def det(A):
    n=len(A)
    s=0
    for p in permutations(range(n)):
        v=1
        for j,k in enumerate(p):
            v*=A[j][k]*(-1)**sum(i>k for i in p[:j])
        s+=v
    return s%13
C,D,F,H,V,U=matrices(4)
Z=comm(C,D)
assert [sum(x*y for x,y in zip(col,[0,3,2,1,3,-1]))%13 for col in zip(*Z)]==[1,0,0,0,0,0]
Z[0]=comm(C,F)[1]
assert det(Z)==3
print(4,Z,det(Z))
C,D,F,H,V,U=matrices(10)
assert C==[[0,1],[0,6]] and U==[[0,11],[0,1]]
z=[(x[0][0]+6*x[0][1])%13 for x in (C,D,F,H,V,U)]
assert z==[6,6,7,8,10,1]
t=[1,1,10]+z[:4]
def sq(h,j):return sum(h[k]*h[j-k]for k in range(len(h))if 0<=j-k<len(h))%13
W=[sq(t,i)for i in range(7)]+[z[4]]
P=W+[0]*5+[-w for w in W]
for i in range(7,17):t.append(7*(P[i]-sq(t,i))%13)
g=(P[19]-sq(t,19))%13
assert g==3 and sum(W)%13==2
print(10,z,g,sum(W)%13)
