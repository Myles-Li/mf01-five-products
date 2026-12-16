"""Postprocessing of 7 certified identities. The algebra works independently of how they were found."""
from pathlib import Path
from flint import nmod_poly,ctx
from math import comb
import sys,os
if not __debug__:raise RuntimeError('assertions required')
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
ctx.threads=1
def poly(a):return nmod_poly(list(a),13)
s=poly([0,1]);I=s**0;O=s*0
def read(name):
    raw=Path(name).read_bytes()
    assert len(raw)%14==0 and 0<max(raw)<13
    k=len(raw)//14
    D,aux,*rows=[poly(raw[i:i+k])for i in range(0,len(raw),k)]
    H,C=rows[:6],rows[6:]
    assert D and D.leading_coefficient()==1 and D[0] and all(H)
    return D,H,C
def rm(z,f):
    while (g:=z.gcd(f)).degree()>0:
        assert not z%g
        z=z//g
    return z
def factors(label,A,B):
    print(label,A.degree(),flush=True)
    if 0<A.degree()<=1000:
        F=A.factor()[1]
        print('in b:',[(str(f.compose(s-B)),int(k)) for f,k in F],flush=True)
def separate(name,B):
    D,H,C=read(name)
    m=D
    for h in H:m=rm(m,h)
    assert not D%m
    bad=D//m
    assert m.gcd(bad)==I and all(m.gcd(h)==I for h in H)
    print('eliminant',D.degree(),'regular',m.degree())
    factors('exceptional',bad,B)
    return m,bad,H,C
def check(name,B):
    m,bad,H,C=separate(name,B)
    if m.degree()<=0:return bad
    def value(h,z):
        d,a,_=h.xgcd(m)
        assert d==I
        y=(z*a)%m
        assert not (h*y-z)%m
        return y
    c,d,f,h,v,u=[value(t,x)for t,x in zip(H,C)]
    b=s+B
    T=[I,I,b,c,d,f,h]
    def coeff(A,i):
        return sum((A[j]*A[i-j]for j in range(max(0,i+1-len(A)),min(i+1,len(A)))),O)%m
    W=[coeff(T,i)for i in range(7)]+[v]
    P=W+[O]*5+[(-u*t)%m for t in W]+[O]*12
    assert len(P)==33
    # P^7 adjusted by inverse of the square root of P^13 reproduces S.
    # Use the triangular square-root definition here, no normalization of W[1].
    S=T[:]
    for i in range(7,17):S.append(((P[i]-coeff(S,i))*7)%m)
    assert all(coeff(S,i)==P[i]for i in range(17))
    g=(P[19]-coeff(S,19))%m
    end=pow(g,13,m)-sum((pow(w,13,m)*pow(u,19-i,m)for i,w in enumerate(W)),O)
    z=m.gcd(end)
    print('endpoint gcd',z.degree(),'gamma gcd',z.gcd(g).degree())
    for t in (g,u,v):z=rm(z,t)
    print('after units',z.degree())
    if z.degree()>0:
        for i in (17,18):
            z=z.gcd(P[i]-coeff(S,i))
    factors('unresolved regular',z,B)
    return z*bad
if __name__=='__main__':
    residue=check(sys.argv[1],int(sys.argv[2]))
    if residue.degree()>0:print('Still need to check all exceptional roots.')
