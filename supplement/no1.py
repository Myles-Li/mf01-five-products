"""Only the x^31 term vanishes, at the midpoint."""
from centered_system import system,W6,write_centered
from special_bal14 import sparse_odd
from square28 import sparse_local
from joint12 import modlow
from flint import fmpq_mpoly_ctx
from local14 import weight
def inf(a,b):
    R,w,F,G=system(a,b,skip=(1,))
    S=fmpq_mpoly_ctx.get(('z','v','r','s','l'))
    z,v,r,s,l=S.gens()
    fs=[]
    for d,h in zip(W6,F):
        Y=sum(2**i*z**(d-2*i-3*j-4*k-5*p-6*q)*r**j*(1+v)**k*s**p*l**q*u for (i,j,k,p,q),u in h.to_dict().items())
        fs.append(Y)
    return fs
def sym(a,b,D,p=0):
    fs=inf(a,b)
    w=(1,2,3,3,2)
    if p:fs=modlow(fs,w,D,p)
    return sparse_odd(fs,D,w,(1,0,1,1,0),p)
def local11(d,p=0):
    R,w,F,G=system(11,16,skip=(1,))
    v=R.gens()
    Y=[h.compose(v[0]-16,v[1],v[2]+120,v[3],v[4]-560) for h in F]
    w=(1,1,1,1,1)
    if p:Y=modlow(Y,w,d,p)
    return sparse_local(Y,d,w,p)
if __name__=='__main__':
    print(local11(5,1009))
    for d in (11,13,15):
        print(sym(10,17,d,1009),flush=True)

def special11(d=21,p=0):
    from math import comb
    from centered_system import coeffs
    from quartic28 import evaluate
    R=fmpq_mpoly_ctx.get(('r2','r3','r4','r5','g'))
    y=R.gens()
    P=[R.constant(0)]*26
    for j in [0,2,3,4,5]:
        cf=coeffs(17-j,17,25)
        var=y[j-2] if j else R.constant(1)
        for i in range(j,26):P[i]+=var*cf[i-j]
    h=coeffs(11,16,25)
    for i in range(6,26):P[i]+=y[4]*26*h[i-6]/(32-i)
    fs=evaluate(P)
    w=(2,3,4,5,9)
    if p:fs=modlow(fs,w,d,p)
    return sparse_local(fs,d,w,p)

def special13(d=20,p=0):
    from math import comb
    from quartic28 import evaluate
    R=fmpq_mpoly_ctx.get(('a','b','l','f','g'))
    a,b,l,f,g=R.gens()
    c=-f-25*g/26
    X=[R.constant(0)]*33
    for i,n,y in [(0,16,R.constant(1)),(0,15,a),(0,14,b),(0,13,c),(1,13,f),(1,14,l)]:
        for j in range(n+1):X[2*j+i]+=y*((-1)**(n-j)*comb(n,j))
    for j in range(13):X[2*j+1]+=g*(25*(-1)**(12-j)*comb(12,j))/(2*j+1)
    fs=evaluate(X[::-1])
    w=(1,2,2,3,9)
    if p:fs=modlow(fs,w,d,p)
    N=lambda d:sum(d-2*i+1 for i in range(d//2+1))
    A=sparse_local(fs,d,w,p)
    return A[:4],A[3]-N(d)+N(d-9),A[-1]

def special12(d=20,p=0):
    from math import comb
    from quartic28 import evaluate
    from centered_system import coeffs
    R=fmpq_mpoly_ctx.get(('r','s','t','u','g'))
    y=R.gens()
    P=[R.constant(0)]*26
    for j in range(5):
        cf=coeffs(17-j,17,25)
        var=y[j-1] if j else R.constant(1)
        for i in range(j,26):P[i]+=var*cf[i-j]
    h=coeffs(17,16,25)
    for i in range(1,26):P[i]-=y[0]*h[i-1]
    h=coeffs(12,15,25)
    for i in range(6,26):P[i]+=y[4]*26*h[i-6]/(32-i)
    assert not P[1]
    fs=evaluate(P)
    w=(1,2,3,4,9)
    if p:fs=modlow(fs,w,d,p)
    return sparse_local(fs,d,w,p)
def full(a,D=79):
    import subprocess
    R,w,F,G=system(a,27-a,skip=(1,))
    path='tmp/no1-%d-%d.txt'%(a,27-a)
    write_centered(R,w,F,79,path)
    return subprocess.check_output(['tmp/cenrank.exe',path,'5',str(D),'1','23456'],text=True).splitlines()[-1]
