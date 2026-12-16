"""Ramified mixed-characteristic replay of the critical derivative at (12,15).
Compute the actual products in Z[r]/(r^8+13,13^5) to precision r^40.
"""
from math import comb
from fractions import Fraction
from flint import nmod_poly,nmod_mat
if not __debug__:raise RuntimeError("enable assertions")
m=13**5
r=nmod_poly([0,1],m)
I=r**0
o=r*0
M=r**8+13
u=r*r
s=I+11*u+10*u**2+6*u**3
rho=r*s%M
eps=u*(6+11*u+12*u**2+7*u**3)%M
g=((8+2*u+5*u**2+7*u**3)*eps**13)%M
H=5*I+7*u+11*u**2+7*u**3

def digit(f,j):
    a,b=divmod(j,8)
    v=int((f%M)[b])
    assert v%13**a==0
    return v//((-13)**a)%13

def prod(f,g):
    t=[o]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            t[i+j]+=x*y
    return [z%M for z in t]

def add(f,g,k=1):
    return [((a if i<len(f) else o)+(g[i] if i<len(g) else o)*k)%M
            for i,a in enumerate(list(f)+[o]*max(0,len(g)-len(f)))]

def linpow(b,d):
    t=[I]
    for i in range(d):t=prod(t,[b,I])
    return t

def initial():
    u=rho*rho%M
    W=[]
    h=Fraction(1)
    for i in range(9):
        z=h.numerator*pow(h.denominator,-1,m)%m
        W=add(W,linpow(-H-1,8-i),eps**i*z)
        h*=Fraction(1-2*i,2+2*i)
    W=prod(linpow(-H,6),W)
    D1=(-u*W[13])%M
    D=[(1-u*W[12]-D1*W[13])%M,D1,u,o,o]
    L=prod(W,D[:3])
    assert L[14:]==[I,o,u]
    return L,D

E=prod(linpow(-H,12),linpow(-H-1,15))
# Integral of 26*Y^11*(Y-1)^14.
P0=[]
for j in range(15):
    h=Fraction(26*(-1)**j*comb(14,j),j+12)
    P0=add(P0,linpow(-H,12+j),h.numerator*pow(h.denominator,-1,m)%m)

def evaluate(L,D):
    K=prod(prod(D[:3],D[:3]),[eps-H-1,I])
    K[4]+=D[3]
    K[5]+=D[4]
    return add(add(prod(L,L),prod(E,K),-1),P0,g)

def lift():
    L,D=initial()
    F=evaluate(L,D)
    assert all(not digit(x,j) for j in range(26) for x in F)
    cols=[]
    for i in range(19):
        A=L.copy()
        B=D.copy()
        if i<14:A[i]+=r**8
        else:B[i-14]+=r**8
        C=add(evaluate(A,B),F,-1)
        cols.append([digit(x,8) for x in C[14:]])
    N=nmod_mat(cols,13).transpose().inv()
    for j in (26,28,30):
        b=nmod_mat(19,1,[digit(x,j)for x in evaluate(L,D)[14:]],13)
        for i,t in enumerate((N*b).entries()):
            if i<14:L[i]=(L[i]-r**j*int(t))%M
            else:D[i-14]=(D[i-14]-r**j*int(t))%M
    F=evaluate(L,D)
    assert all(not digit(x,j) for j in range(32) for x in F[11:12]+F[13:])
    # Divide by eps^13, which is 6*r^26 through precision r^32.
    Q=[(digit(x,26)*11%13)*I+(digit(x-r**26*digit(x,26),28)*11%13)*u+(digit(x,30)*11%13)*u**2 for x in F[:13]]
    return L,Q

def main():
    L,F=lift()
    assert F[12]==3+4*u+4*u**2 and F[9]==4+10*u+9*u**2
    S=[L[i]*rho**(14-i)%M for i in range(15)]+[o,I]
    B=[o]*8+[I]
    for k in range(15,7,-1):
        B[k-8]=((S[k]-prod(B,B)[k])/2)%M
    J=add(prod(B,B),S,-1)
    assert all(not digit(J[7],j)for j in range(8))
    G=[f*rho**(12-i)%M for i,f in enumerate(F)]
    # Higher omitted terms multiply odd coefficients of order at least r^3.
    A=G.copy()
    Q=[o]*5
    for i in range(12,7,-1):
        Q[i-8]=A[i]
        A=add(A,[o]*(i-8)+B,-Q[i-8])
    Q[0]=o
    assert all(not digit(A[7],j)for j in range(8))
    Z=prod(Q,Q)
    Z=add(Z,B,-Z[8])
    def test(w):
        h=add(add(Z,A,-4*w),J,4*w*w)
        return [[int((h[i]%M)[j])%13 for j in ords]for i,ords in [(6,(0,2,4)),(5,(3,5,7)),(3,(3,5,7))]]
    d=[(i,test(12+12*u+u*u*i))for i in range(13)if test(12+12*u+u*u*i)[0]==[0,0,0]]
    assert d==[(5,[[0,0,0],[0,0,3],[0,0,0]])]
    print("direct product and division replay",d)

if __name__=="__main__":main()

