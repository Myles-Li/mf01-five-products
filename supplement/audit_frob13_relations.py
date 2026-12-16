"""Standalone depressed-chart certificate, Python and python-flint only.
With gamma nonzero, verify 22 polynomial identities by direct
multiplication. At b=0 all five other variables vanish. At b=1 use
the invertible matrix of the binary resultant. No rank logs.
"""
import gzip,json,os
from itertools import product
from functools import lru_cache
from flint import nmod_mpoly_ctx,nmod_mat,ctx
if not __debug__:raise RuntimeError("assertions required")
ctx.threads=1
if os.name=='nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
R=nmod_mpoly_ctx.get(tuple('bcdefu'),13)
b,c,d,e,f,u=R.gens()
zero=b*0
one=zero+1
w=(2,3,4,5,6,13)
def convolution(X,Y,count):
    return [sum((X[i]*Y[j-i] for i in range(max(0,j+1-len(Y)),min(j+1,len(X)))),zero) for j in range(count)]
def power(V,n,count):
    T=[one]
    for _ in range(n):T=convolution(T,V,count)
    return T
def equations():
    M=[one,zero,b,c,d,e,f]
    P=M+[zero]*6+[-2*u*x for x in M]+[zero]*13
    # P^13 is 1 up to order 25 in the reversed expansion.
    S=power(P,7,17)
    B=power(P,10,9)
    J=[x-y for x,y in zip(convolution(B,B,17),S)]
    G=[x-y for x,y in zip(convolution(S,S,33),P)]
    assert not any(J[:9]+G[:17]) and not B[1]
    E=G[:];L=[]
    for i in range(20,24):
        a=E[i];L.append(a)
        for j in range(9):E[i+j]-=a*B[j]
    assert not any(E[20:24])
    def proj(X):
        V=[x-X[0]*y for x,y in zip(X,B)]
        return V[3],V[5]-c*V[2]
    return [J[9],G[17],G[18],L[1],E[25]],G[19],list(map(proj,[J[8:],E[24:],convolution(L,L,9)]))
def weight(m):return sum(i*j for i,j in zip(w,m))
def unpack(X):
    dct={}
    for term in X:
        assert len(term)==7 and all(type(i)==int and i>=0 for i in term) and 0<term[-1]<13
        m=tuple(term[:6])
        assert m not in dct
        dct[m]=term[-1]
    return R.from_dict(dct)
def check():
    F,gamma,JQ=equations()
    seed=gamma**3
    with gzip.open("frob13_relations.json.gz","rt",encoding="ascii") as f0:cert=json.load(f0)
    rules={}
    for row in cert:
        assert len(row)==6
        v,*co=map(unpack,row)
        assert v*seed==sum((a*p for a,p in zip(co,F)),zero)
        vd=v.to_dict()
        m=min(vd)
        assert not m[0] and vd[m]==1 and m not in rules
        assert all(weight(t)==weight(m) for t in vd)
        rules[m]=[(t,(-int(a))%13) for t,a in vd.items() if t!=m]
    assert len(rules)==22
    print('All 22 multiplier identities valid',flush=True)
    def divides(m,t):return all(a<=b for a,b in zip(m,t))
    bounds=[]
    for i in range(1,6):
        bounds.append(min(m[i] for m in rules if m[i] and sum(m)==m[i]))
    B=[m for m in product(range(1),*map(range,bounds)) if not any(divides(q,m) for q in rules)]
    assert len(B)==44 and not any(B[0]) and max(map(weight,B))==19
    # At b=0 all weight >19 monomials in the other variables vanish,
    # e.g. gamma^2 at weight 38.
    assert all(weight(m)==19 for m in gamma.monoms())
    print('b=0 weights <=19, so gamma^2=0. b=1 spanning set',len(B),flush=True)
    # At b=1 discard the first exponent. At fixed weight a rule
    # increases the lexicographic order unless the weight has dropped.
    @lru_cache(None)
    def red(m):
        if m in B:return tuple(int(m==t) for t in B)
        h=next(t for t in rules if divides(t,m))
        ans=[0]*len(B)
        for t,a in rules[h]:
            sub=(0,)+tuple(m[i]-h[i]+t[i] for i in range(1,6))
            assert weight(sub)<weight(m) or (weight(sub)==weight(m) and sub>m)
            for j,z in enumerate(red(sub)):ans[j]+=a*z
        return tuple(x%13 for x in ans)
    def action(p):
        M=[]
        for m in B:
            v=[0]*len(B)
            for t,a in p.to_dict().items():
                h=(0,)+tuple(int(m[i]+t[i]) for i in range(1,6))
                for j,z in enumerate(red(h)):v[j]+=int(a)*z
            M.append([i%13 for i in v])
        return nmod_mat(M,13)
    (A,B0),(D,H),(U,V)=[[action(x) for x in pair] for pair in JQ]
    T=A*V-B0*U
    res=T*T-4*(A*H-B0*D)*(D*V-H*U)
    assert res.det()
    print('resultant matrix determinant',res.det(),flush=True)
if __name__=='__main__':check()
