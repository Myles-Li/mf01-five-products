"""Sole 14-end triple. Recompute the two linear forms and endpoint residual conditions."""
from multiple168 import *
W=[I*(-1)**j*comb(6,j)for j in range(7)]
S=W+[O]*10
f,J,B,gate=Sgate(S)
A=[comb(5+i,i)*I for i in range(7)]
cols=[mult(W,A[::-1])]+[mult(W,[O]*(6-y)+[I]+[O]*y)for y in [4,5,6]]
v=[12*a+8*b,2*a+10*b,a,b]
G=[dot(v,h)for h in zip(*cols)]
L,E,Q=gate(G)
J7=[I,-3*I,-1-B[1]*3/2]
J8=[O,I,3+B[1]*3/2]
def gcd(fs):
    a=fs[0]
    for f in fs[1:]:a=a.gcd(f)
    return a
print(B,L,E,Q,J7,J8)
print("gcd",gcd(minors(E,Q)),gcd(minors(E,J7)),dot(E,minors(J7,J8)))
print("gcd",gcd(L),gcd(E))
Y=[dot(v,h)for h in zip(A,[O]*4+[I,O,O],[O]*5+[I,O],[O]*6+[I])]
h=[(h-v[0]*comb(5+i,i))for i,h in enumerate(Y+[O]*3)]
A10=mult(h,[comb(5+i,i)*I for i in range(10)])[:10]
print("t11..16",A10[4:][::-1])

assert not f
assert gcd(L)==I
E0=[I*10,I*2,I*3]
assert gcd(minors(E0,Q))==I and dot(E0,minors(J7,J8))==3*I
assert A10[4:][::-1]==[11*a+b,3*a+3*b,2*a+2*b,9*a+3*b,8*b,2*a+10*b]
M=[list(row)for row in zip(*(gate(c,True)for c in cols))]
V=echelon(M,a,len(cols))
assert V==[[12*I,2*I,I,O],[8*I,10*I,O,I]]
print('kernel',V)
x=Poly([0,1],13)
d=[x**0,x**0/2]
for k in range(2,8):
    d.append(((x if k==2 else 0)-sum(d[i]*d[k-i]for i in range(1,k)))/2)
assert d[6]==9*x**3+2*x*x+x+7
assert d[6](7)==1 and d[6].gcd(d[7])==x+3
print('square normalized coefficients',d[6],d[7])
