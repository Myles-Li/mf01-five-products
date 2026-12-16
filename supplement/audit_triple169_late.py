"""Independent verification of two separate triple roots when nu(L4)>1=10*ell.
Pure Python, descending x, ascending z=t^2. Computation in Z/169[z]/z^7.
"""
from math import comb
from itertools import permutations
if not __debug__:raise RuntimeError("require assertions")
P=13**2
O=(0,)*7
def scalar(x):return (x%P,)+(0,)*6
def add(*A):return tuple(sum(t)%P for t in zip(*A)) if A else O
def scale(k,a):return tuple(k*x%P for x in a)
def mul(a,b):return tuple(sum(a[i]*b[j-i] for i in range(j+1))%P for j in range(7))
def conv(F,G,j):
    return add(*(mul(F[k],G[j-k])for k in range(max(0,j-len(G)+1),min(j+1,len(F)))))
def product(F,G):return [conv(F,G,k)for k in range(len(F)+len(G)-1)]
def root(F,n):
    assert F[0]==scalar(1)
    r=[scalar(1)]
    for k in range(1,n+1):r.append(scale(85,add(F[k],scale(-1,conv(r,r,k)))))
    return r
def read_rows(F):
    assert len(F)==33 and F[1]==O
    S=root(F,16);B=root(S,8)
    G=[add(conv(S,S,k),scale(-1,F[k]))for k in range(33)]
    L=[]
    for k in range(20,24):
        term=G[k];L.append(term)
        for i,x in enumerate(B):G[k+i]=add(G[k+i],scale(-1,mul(term,x)))
    return G[17],G[19],L[1],G[25],L[3]
def cubic(sign,a,b):
    # (x-sign)^3 + z*a*(x-sign)+sign*b*z^2
    return [scalar(1),scalar(-3*sign),(3,a%P,0,0,0,0,0),((-sign)%P,(-sign*a)%P,(sign*b)%P,0,0,0,0)]
def endpoint(d):
    return [scalar(comb(13,i//2)*(d-1)**(i//2) if not i%2 else 0)for i in range(27)]
def check_final():
    # Test all v, not just v^5=1. No reference to precomputed K column.
    for v in range(13):
        N=product(cubic(1,1,6),cubic(-1,v,6*v*v))
        W=read_rows(product(endpoint(3),N))
        assert all(not x[1]%13 for x in W)
        out=add(*(scale(k,row)for k,row in zip((9,0,4,10,4),W)))
        assert all(not out[j]%13 for j in range(6))
        assert out[6]%13==(6+v-v**5+7*v**6)%13
        assert out[1]//13==(10+3*v)%13
    assert (4+9)%13==0
    print("D=3: z^6 = 6+v-v^5+7v^6, [z]/13 = 10+3v, obstruction = 9(v-1)")
from math import prod
def det(rows):
    n=len(rows)
    return sum((-1)**sum(p[j]<p[i]for j in range(n)for i in range(j))*prod(rows[i][p[i]]for i in range(n))for p in permutations(range(n)))%13
def column(terms):
    N=product(cubic(1,0,0),cubic(-1,0,0))
    F=product(endpoint(3),N)
    for i,w in terms.items():
        F[32-i]=add(F[32-i],(0,w%P,0,0,0,0,0))
    return tuple(x[1]%13 for x in read_rows(F))
def check_matrices():
    def m(k):
        out={}
        for j in range(17-k):
            for l in range(1,k+1,2):
                d=2*j+l
                out[d]=out.get(d,0)+2*(-1)**(16-k-j)*comb(16-k,j)*comb(k,l)
        return column(out)
    def T(d):
        return column({1+2*k:comb(12,k)*(d-1)**(12-k) for k in range(13)})
    R,S=m(9),m(10)
    H=column({13+2*i:(-1)**(3-i)*comb(3,i)for i in range(4)})
    J=column({13:1})
    assert det([R,S,H,J,T(3)])
    q=(9,0,4,10,4)
    dot=lambda row:sum(v*w for v,w in zip(row,q))%13
    assert not any(map(dot,[R,S,T(3),J])) and dot(H)
    B=[R,S,H,J]
    assert det([x[:4] for x in B])
    for d in range(13):
        coeff=(3*d**9+9*d**7+10*d**6+5*d**5,6*d**9+11*d**7+4*d**6,4*d**9+4*d**7,3*d**9+5*d**7)
        diff=[(t-sum(x*y for x,y in zip(coeff,col)))%13 for col,t in zip(zip(*B),T(d))]
        assert diff==[0,0,0,0,4*d**7*(d+1)*(d+2)%13]
        if d in (11,12):
            assert (d*coeff[0]-(9*d+2)*coeff[1])%13
    X,V,W,U=[column({i:1})for i in (25,23,21,19)]
    Z=tuple((x-y)%13 for x,y in zip(H,J))
    diff=tuple((11*x+y)%13 for x,y in zip(R,S))
    ds=[det([diff,*G])for G in ((X,V,H,J),(X,V,W,Z),(X,V,W,U))]
    print("raw five-column determinants",ds)
    assert all(ds)
if __name__=='__main__':
    check_final()
    check_matrices()
