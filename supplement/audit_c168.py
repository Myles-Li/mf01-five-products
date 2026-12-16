"""Recompute C from descending square-root recurrence, not P^7 and P^10."""
from flint import nmod_mpoly_ctx
from math import comb
from itertools import combinations
from lastgate import forms
R=nmod_mpoly_ctx.get(('x','r','s'),13)
x,r,s=R.gens()
I=x**0; O=x*0
def L(k,d=0):
    return [I*comb(k,(32-i-d)//2)*(-1)**(k-(32-i-d)//2)
            if 0<=32-i-d<=2*k and (32-i-d)%2==0 else O for i in range(33)]
def add(*rows):
    return [sum(t) for t in zip(*rows)]
def scale(t,y):return [z*t for z in y]
def det(A):
    if len(A)==1:return A[0][0]
    return sum(((-1)**j*t*det([row[:j]+row[j+1:]for row in A[1:]])
               for j,t in enumerate(A[0])if t),O)
def columns(X,V):
    P=add(L(16),scale(X,L(15)),scale(V,L(14)))
    def read(P):
        F,L,j,e,q=forms(P)
        return [F[i]for i in (9,17,19,21,25,18)]+j+e+q
    def d(Y):
        return [p.derivative(2).subs({'s':0})for p in read(add(P,scale(s,Y)))]
    return read(P),d
def odd(X,V):
    base,d=columns(X,V)
    assert not any(base[:6])
    A=add(L(3,13),scale(X,L(2,13)),scale(V,L(1,13)))
    M=[d(t)for t in (L(14,1),L(13,1),L(0,13),L(11,1),A,L(9,1),L(12,1))]
    return base,list(map(list,zip(*M)))
def c1():
    base,d=columns(O,x)
    def K(z,h):return 4*r**2*z[h+6]-4*r*z[h+9]+z[h+12]
    f=d(L(13))
    def corr(i):
        h=d(L(i))
        return (K(h,0)*f[5]-K(f,0)*h[5])
    D=(5*x**4-64*r)*(7*x**4+64*r)/20480
    D9=11*x**3*(x**4+3*r)
    assert corr(11)==f[5]*D and x*corr(9)==f[5]*(x*D9+8*r*r)
    _,M=odd(O,x)
    rows=M[:5]+[[K(row,i)for row in zip(*M)]for i in [1,2]]
    def first(n):return [w[:n] for w in rows]
    for delta in [False,True]:
        Y=first(5)
        a=det(Y[:5])
        if delta:
            for i,row in enumerate(Y):row.append([O,O,O,O,O,I,-2*I][i])
            Y.append([O,O,O,-D,-4*r,-I/2])
        b,c=[det(Y[:4]+([Y[5]] if delta else [])+[row]) for row in Y[-2:]]
        assert a.gcd(b.resultant(c,1))==x**7
        assert a.gcd(b.derivative(1).derivative(1)).gcd(c.derivative(1).derivative(1))==x**5
    Y=first(6)
    for i,row in enumerate(Y):row.append([O,O,O,O,O,I,-2*I][i])
    Y.append([O,O,O,O,-4*x*r,-x*D9-8*r*r,-x/2])
    for h in (7*x**4,8*x**4):
        W=[[z.compose(x,h,O)for z in row]for row in Y]
        assert det(W[:7]).gcd(det(W[:6]+W[7:]))==x**13
    print('C1 passed')
def c2():
    base,M=odd(x,-x**2/2)
    assert base[6::3]==[O,9*x**13,O]
    for k,n in [(7,13),(13,31)]:
        A=[row[:5]+row[-1:] for row in M[:5]+M[k:k+2]]
        g=O
        for sub in combinations(A,6):g=g.gcd(det(list(sub)))
        assert g==x**n
    print('C2 passed')
if __name__=="__main__":c1();c2()
