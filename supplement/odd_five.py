"""Exact five-product example for odd matrix polynomials, over Q.
The argument and degree bound do not rely on enumeration.
"""
from fractions import Fraction as Q
from math import comb
def pad(a,n):return list(a)+[Q(0)]*(n-len(a))
def lin(*args):
    n=max(len(a)for c,a in args)
    v=[Q(0)]*n
    for c,a in args:
        for i,b in enumerate(a):v[i]+=c*b
    return v
def mul(a,b):
    v=[Q(0)]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):v[i+j]+=c*d
    return v
def prepare(Q8):
    assert len(Q8)==9 and Q8[8]
    B=[Q(c)/Q8[8] for c in Q8]
    c=B[7]/2
    u=(B[6]-c*c)/2
    v=(B[5]-2*c*u)/2
    d=(2*u*v-B[3]-c*(u*u+2*c*v-1-B[4]))/2
    t=[0,v,u,c,1];w=[0,d,1]
    P=mul(lin((1,t),(1,w)),lin((1,t),(-1,w)))
    rem=lin((1,B),(-1,P))
    assert not any(rem[5:]) and rem[3]==c*rem[4]
    return c,u,v,d,rem[4],rem[2],rem[1],rem[0]
def check():
    a=[Q(comb(2*i,i),4**i)for i in range(9)]
    c,u,v,d,r4,r2,r1,r0=prepare(a)
    I=[Q(1)];x=[Q(0),Q(1)]
    y=lin((1,I),(-1,mul(x,x)))       # 1
    z=mul(y,y)                        # 2
    C=mul(z,lin((1,z),(c,y)))         # 3
    T=lin((1,C),(u,z),(v,y))
    W=lin((1,z),(d,y))
    P=mul(lin((1,T),(1,W)),lin((1,T),(-1,W))) # 4
    U=lin((1,P),(r4,C),(r2,z),(r1,y),(r0,I))
    f=mul(x,lin((a[8],U)))            # 5
    assert all(t==0 for t in f[::2])
    assert sum(f)==1 and sum((-1)**i*v for i,v in enumerate(f))==-1
    assert [(i+1)*v for i,v in enumerate(f[1:])]==[17*a[8]*(-1)**(i//2)*comb(8,i//2) if i%2==0 else 0 for i in range(17)]
    print('degree',len(f)-1,'positive derivative factor',17*a[8])
    print('coefficients',*prepare(a))
    print('powers of x',*f)
if __name__=='__main__':check()
