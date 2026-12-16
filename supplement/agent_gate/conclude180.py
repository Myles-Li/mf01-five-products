"""Independent tail check for k=1 on any certificate of the declared shape."""
from pathlib import Path
import ctypes,os
from flint import nmod_poly,ctx
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
here=Path(__file__).resolve().parent
X=nmod_poly([0,1],13)
I=X**0;O=X*0

def away(f,g):
    while f.degree()>0:
        h=f.gcd(g)
        if h.degree()==0:break
        f=f//h
    return f

def describe(f,label):
    print(label,'degree',f.degree(),flush=True)
    if 0<f.degree()<=1000:
        lin=[((int(r)+1)%13,k)for r,k in f.roots()]
        print('T values',sorted(lin),'nonlinear degree',f.degree()-sum(k for r,k in lin),flush=True)
        h=away(f,X**13-X)
        if h.degree()>0:print('remaining nonlinear factors',h.factor(),flush=True)

def read():
    raw=(here/'final.coeff').read_bytes()
    n=26647
    assert len(raw)==12*n and max(raw)<13
    pols=[nmod_poly(list(raw[i:i+n]),13)for i in range(0,len(raw),n)]
    d0,d,*tail=pols
    assert d0 and d and not d%d0 and int(d0[0])!=0
    H=tail[:5];C=tail[5:]
    regular=d0
    for h in H:regular=away(regular,h)
    exc=d0//regular
    print('degrees d0/d/regular/raw exception',d0.degree(),d.degree(),regular.degree(),exc.degree(),flush=True)
    print('degrees H,C',[h.degree()for h in H],[x.degree()for x in C],flush=True)
    for h,c in zip(H,C,strict=True):
        z=exc//away(exc,h)
        exc=exc//away(z,c)
    describe(exc,'possible exception')
    data=[]
    for h,c in zip(H,C,strict=True):
        one,a,b=h.xgcd(regular)
        assert one==I
        s=a*c%regular
        assert not (h*s-c)%regular
        data.append(s)
    return regular,data,exc

def tail(m,coords,certificate=False):
    if m.degree()<=0:return I
    def conv(x,y,k):
        return sum((x[i]*y[k-i]for i in range(max(0,k+1-len(y)),min(k+1,len(x)))),O)%m
    def mul(x,y,d):
        return [conv(x,y,j)for j in range(d+1)]
    def power(x,n,d):
        v=[I]
        while n:
            if n%2:v=mul(v,x,d)
            n//=2
            if n:x=mul(x,x,d)
        return v
    z,c,d,e,g=coords
    Q=[I,I+2*z,(I+X+3*z*z)%m,c,d,e]
    Qz=O
    for x in Q:Qz=(Qz*z+x)%m
    P=mul(power([I,-z],15,20),Q,32)
    P[6]=(P[6]+g)%m;P[19]=(P[19]-2*pow(z,13,m)*g)%m
    assert P[0]==P[1]==I
    # Here p=1 fixes P[1]=1. Use Frobenius powers to take both roots.
    S=power(P,7,16)
    for j in range(13,17):S[j]=(S[j]-7*S[j-13])%m
    B=power(P,10,8)
    G=[(x-y)%m for x,y in zip(mul(S,S,32),P,strict=True)]
    J=[(x-y)%m for x,y in zip(mul(B,B,16),S,strict=True)]
    assert not any(G[:17]+J[:9])
    U=mul(G[20:26],power(B,12,5),5)
    L=U[:4]
    E=[(G[j+20]-x)%m for j,x in enumerate(mul(B,L,9))]
    assert not any(E[:4]) and not (E[5]-B[1]*E[4]-U[5])%m
    high=[J[9],G[17],G[18],G[19],(L[1]-7*B[1]*L[0])%m,U[5]]
    def proj(v):
        r=[(v[i]-v[0]*B[i])%m for i in range(6)]
        return [r[2],r[3],(r[5]-7*B[1]*r[4])%m]
    j=proj(J[8:]);eta=proj(E[4:]);q=proj(mul(L,L,5))
    from itertools import permutations
    det=O
    for a,b,c in permutations(range(3)):
        sign=(-1)**((a>b)+(a>c)+(b>c))
        det=(det+sign*(j[a]*eta[b]%m)*q[c])%m
    g0=m
    for x in high:g0=g0.gcd(x)
    both=g0.gcd(det)
    print('degrees high / determinant / both',g0.degree(),m.gcd(det).degree(),both.degree(),flush=True)
    describe(both,'before regular restrictions')
    if certificate:
        assert m.gcd(det)==m.gcd(g)==(X-2)**13
        assert [int(f(2))for f in coords]==[5,1,10,0,0]
        print('gcd(m,det)=gcd(m,g)=(Y-2)^13; z,c,d,e,g at T=3 are 5,1,10,0,0',flush=True)
    for name,x in zip(('z','g','e','Qz'),(z,g,e,Qz),strict=True):
        both=away(both,x)
        print('after',name,'nonzero',both.degree(),flush=True)
    describe(both,'after regular restrictions')
    return both

if __name__=='__main__':
    m,coords,exc=read()
    assert m.degree()==16418
    expected=I
    for t,k in [(0,19),(2,18),(4,17),(6,6),(8,4),(10,33),(11,3),(12,15)]:
        expected*=((X+1-t)**k)
    assert exc==expected
    extra=tail(m,coords,True)
    remaining=exc*extra
    describe(remaining,'all remaining')
    assert not away(remaining,X**13-X).degree()
