"""Independent audit of all endpoint sums >= 28 with product >=168.
Runs single-process arithmetic. No use of the project's formula constructors.
"""
import sys,os,ctypes
from math import comb,gcd,lcm
from pathlib import Path
from functools import reduce
from itertools import combinations
if os.name=='nt':
    from ctypes import wintypes
    K=ctypes.windll.kernel32
    K.GetCurrentProcess.restype=wintypes.HANDLE
    K.SetPriorityClass.argtypes=[wintypes.HANDLE, wintypes.DWORD]
    if not K.SetPriorityClass(K.GetCurrentProcess(),0x40):raise ctypes.WinError()
if not __debug__: raise RuntimeError("assertions required")
from flint import fmpq,fmpq_mpoly_ctx as C,fmpq_poly as Poly,ctx
ctx.threads=1
own=Path(__file__).resolve().parent
Q=fmpq
x=Poly([0,1])
def choose(d,n):
    return reduce(lambda v,k:(v*(d-k))/(k+1),range(n),Q(1))
def dot(v,w): return sum(i*j for i,j in zip(v,w))
def mons(ds,d):
    if not ds:
        if d>=0:yield ()
    else:
        for i in range(1+d//ds[0]):
            for q in mons(ds[1:],d-i*ds[0]): yield (i,)+q
def paircover():
    pairs=[(a,b) for a in range(1,33) for b in range(a,33) if 28<=a+b<=33 and a*b>=168]
    minimal=[(a,b) for a,b in pairs if not any((i,j)!=(a,b) and i<=a and j<=b for i,j in pairs)]
    assert len(pairs)==50 and minimal==[(7,24),(8,21)]+[(i,28-i) for i in range(9,15)]
    print("cover",len(pairs),"by",minimal)
def root(A,m):
    S=[A[0]]
    for j in range(1,m+1):
        S+=[((A[j] if j<len(A) else 0)-sum(S[k]*S[j-k] for k in range(1,j)))/2]
    return S
def series(B,m,r=1):
    A=[B[0]**0,*B]
    for _ in range(r): A=root(A,m)
    return A
def endpoly(a,b,pars,bal=False):
    n=33-a-b
    assert len(pars)==n
    z=pars[0]*0
    C1=[z+1]
    for _ in range(b-1):
        C1=[p-q for p,q in zip(C1+[z],[z]+C1)]
    if bal:C1=[v for a in C1 for v in (a,z)]
    Q=[1,*pars]
    return [sum((32*Q[i]*C1[j-i] for i in range(n+1) if 0<=j-i<len(C1)),z)/(32-j) for j in range(32)]
def test31(a=7):
    R=C.get(('p','q'))
    t,u=R.gens()
    b=31-a
    v=endpoly(a,b,(t,u))
    y=root(v,19)
    A=y[17].resultant(y[19],1)
    B=y[17].resultant(y[18],1)
    G=A.gcd(B)
    assert G and A and B
    if a==7:
        assert G==(t+Q(1,4))**5 and sum(v)==-(1+4*t)/7888725-4*u/1781325
    base=Q(a+1,32) if a%2 else Q(a,32)
    t0=-base if a%2 else -1-base
    u0=0 if a%2 else base
    while G and G%(t-t0)==0:G=G//(t-t0)
    if not G.is_constant():
        G=G.gcd(y[18].resultant(y[19],1))
    assert G.is_constant(),(a,G)
    F=reduce(lambda a,b:a.gcd(b),[w.subs({'p':t0}) for w in y[17:20]])
    assert F and not sum(v).subs({'p':t0})%F and not F%(u-u0)
    print("sum 31",a,"ordinary gcd support",t0,u0,"fiber rank",F.total_degree(),flush=True)

def poly6(P):
    # Negative Laurent tails divided by the full fourth root.
    S=root(P,25)
    B=root(S,9)
    G=[-2*sum(S[i]*S[k-i] for i in range(k-16)) for k in range(17,26)]
    C=[P[0]]
    for i in range(1,6): C.append(-sum(C[i-j]*B[j] for j in range(1,i+1)))
    return [-2*B[9],*G[:3],G[4]-3*B[1]*G[3]/2,dot(G[3:],C[::-1])]
def rankq(F,d,w,sign=None,sector=0,residue=2):
    # Fraction-free elimination of every truncated monomial multiple.
    def allowed(m):return sign is None or dot(m,sign)%residue==sector
    B=[u for u in mons(w,d) if allowed(u)]
    key=lambda t:(dot(t,w),t[::-1])
    ids={m:i for i,m in enumerate(sorted(B,key=key))}
    rr={}
    nrows=0
    def reduceRow(r):
        while r:
            i=min(r)
            a=r[i]
            if i not in rr:
                g=reduce(gcd,r.values())
                rr[i]={h:k//g for h,k in r.items()}
                return
            prev=rr[i]
            b=prev[i]
            g=gcd(a,b)
            L,R=b//g,a//g
            if L!=1:r={h:k*L for h,k in r.items()}
            for h,k in prev.items():
                v=r.get(h,0)-R*k
                if v:r[h]=v
                elif h in r:del r[h]
            if r and (abs(L)>255 or abs(R)>255):
                g=reduce(gcd,r.values())
                if g>1:r={h:k//g for h,k in r.items()}
    def items(F):
        for f in F:
            D={m:c for m,c in f.to_dict().items() if dot(m,w)<=d}
            if not D: continue
            den=lcm(*(int(q.q) for q in D.values()))
            L=[(m,int(q.p)*(den//int(q.q)),dot(m,w)) for m,q in D.items()]
            lo=min(j for _,_,j in L)
            for t in mons(w,d-lo):
                u=dot(t,w)
                if sign is not None:
                    e=[(dot(m,sign)+dot(t,sign))%residue for m,_,j in L if j+u<=d]
                    assert min(e)==max(e)
                    if e[0]!=sector: continue
                yield (u+lo,L,t,u)
    for _,L,t,u in sorted(items(F),key=lambda row:(len(row[1]),-row[0])):
        r={ids[tuple(a+b for a,b in zip(t,m))]:c for m,c,k in L if k+u<=d}
        assert r
        nrows+=1
        reduceRow(r)
    return nrows,len(B),len(rr),len(B)-len(rr)

def product(A,B):
    return [sum(A[i]*B[k-i] for i in range(max(0,k-len(B)+1),min(len(A),k+1))) for k in range(len(A)+len(B)-1)]
def binom(n):
    return [Q(comb(n,i)*(-1)**i) for i in range(n+1)]
def local28(a):
    b=28-a
    r,s,t,u=C.get(('r','s','t','u')).gens()
    if a%2:
        D={'9':19,'13':20,'17':23}[str(a)]
        X=[r**0,r,s,t]
        B=product(binom(b),[r**0,u-1])
        F=[*root(X,(a+3)//2+3)[-3:],u**((b+3)//2)]
        w=(1,2,3,1)
    elif a==10:
        D=21
        X=[r**0,r,s]
        v=[r**0,t-2,1-t+u]
        B=product(binom(b),v)
        F=[*root(X,(a+2)//2+2)[-2:],*series([t,u],(b+2)//2+2)[-2:]]
        w=(1,2,1,2)
    else:
        D=18 if a==12 else 23
        X=[r**0,r,s,t,u]
        B=binom(b)
        F=root(X,(a+4)//2+4)[-4:]
        w=(1,2,3,4)
    P=product(X,B)
    F.append(root(root(P,9),9)[-1])
    stats=rankq(F,D,w)
    assert stats[-1]=={9:321,13:509,17:684,10:649,12:160,16:323}[a],stats
    if a==10:
        subset=F[-1].compose(r,r*r/4,t,t*t/4)
        assert min(sum(m) for m in subset.monoms())==4
        assert subset.to_dict()[(4,0,0,0)]==Q(5,2048)
    if a in (12,16):
        subset=F[-1].compose(2*r,r*r+2*s,2*r*s,s*s)
        assert min(dot(m,w) for m in subset.monoms())==(a+4)//4+1
    print('finite chart',a,b,stats,flush=True)

limit29={8:22,10:16,12:18,14:15,16:14,18:17,20:10}
def local29(a):
    b=29-a
    r,s,t,d=C.get(('r','s','t','d')).gens()
    if a%4==0:
        M=[r**0,r-3,3-2*r+s,-1+r-s+t]
        weights=(1,2,3,1+(32-a)//2)
    else:
        M=[r**0,r+t-1,s-r,-s]
        weights=(1,2,1,1+min(a+2,30-a)//2)
    P=product(M,binom(b))
    # x^(a-1)(x-1)^(b-1), integrate
    for k,h in enumerate(binom(b-1),4):P[k]+=32*h*d/(32-k)
    F=poly6(P)
    D=limit29[a]
    assert D<4*weights[-1]
    stats=rankq(F,D,weights)
    assert stats[-1]=={8:167,10:123,12:105,14:161,16:61,18:183,20:31}[a],stats
    print("special 29",a,b,stats,flush=True)
def local14():
    r,h,s,k,g=C.get(('r','h','s','k','g')).gens()
    M=[r**0,2*r,-2+2*h+2*s,4*k-2*r,1-2*h+2*s]
    P=product(M,[q for v in binom(14) for q in (v,Q(0))][:-1])
    for i,y in enumerate(binom(13)):P[5+2*i]+=27*g*y/(27-2*i)
    F=poly6(P)
    w=(1,1,2,2,9)
    stats=rankq(F,19,w,(1,0,0,1,1),1)
    assert stats==(1377,1480,1135,345),stats
    sq=product([r**0,r,h-1],[r**0,r,h-1])
    U=product(sq,[q for v in binom(14) for q in (v,Q(0))][:-1])
    J=poly6(U)
    assert all(not q for q in J[1:]) and min(map(sum,J[0].monoms()))==5
    print("special balanced",stats,flush=True)

def tail_map(a):
    # output P[6:26] by integrating the derivative after exact monic
    # division. Row i maps p_j to p_i after inserting h^(i-j).
    W=[[Q(i==j) for j in range(6)] for i in range(6)]
    if a==14:L=[q for y in binom(13) for q in (y,Q(0))]
    else:L=binom(27-a)
    for j in range(6):
        q=[]
        for k in range(6):
            q.append((32-k)*W[k][j]-sum(q[h]*L[k-h] for h in range(k)))
        for i in range(6,26):
            if not j:W.append([])
            W[i].append(sum((q[h]*L[i-h] for h in range(6) if i-h<len(L)),Q(0))/(32-i))
    return W
def boundary(a,v):
    from flint import fmpq_mat
    A=C.get(('z','t'))
    if v:
        free=[1,3,4];eq=[0,1,2]
        D,chi=(23,1) if a==14 else (24,0)
    else:
        free=[1,2,3];eq=[0,2,3]
        D,chi=(9,1) if a==14 else (12,0)
    r=2 if v else 4
    alt=[i for i in range(6) if i not in eq]
    W=tail_map(a)
    z=Poly()
    def new():
        return [[z]*26 for _ in range(D+1)]
    P,S,B,G,L,F=[new() for _ in range(6)]
    P[0][:6]=[Poly([n]) for n in [1,0,v,0,1,0]]
    P[1][5]=x
    def layer(k):
        for i in range(6,26):
            P[k][i]=sum((P[k+j-i][j]*W[i][j] for j in range(6) if k+j>=i and W[i][j]),z)
        def pr(H,U,i,j):
            return sum((H[h][i]*U[k-h][j] for h in range(k+1) if H[h][i] and U[k-h][j]),z)
        S[k][0]=B[k][0]=P[k][0]
        for d,Y,T in [(16,S,P),(8,B,S)]:
            for i in range(1,d+1):
                Y[k][i]=(T[k][i]-sum((pr(Y,Y,j,i-j) for j in range(1,i)),z))/2
        for i in range(17,26):
            G[k][i]=sum((pr(S,S,j,i-j) for j in range(i-16,17)),z)-P[k][i]
        for i in range(6):
            L[k][i]=G[k][20+i]-sum((pr(B,L,j,i-j) for j in range(1,i+1)),z)
        F[k]=[sum(pr(B,B,j,9-j)for j in range(1,9))-S[k][9],
              *G[k][17:20],L[k][1]-pr(B,L,1,0)/2,L[k][5]]

    layer(0)
    assert not any(F[0])
    mat=[]
    for col in free:
        U=P[0][:]
        U[col]+=x
        f=poly6(U)
        mat.append([f[i][1] for i in eq])
    inv=fmpq_mat(mat).transpose().inv()
    for k in range(1,D+1):
        layer(k)
        for j,m in enumerate(free):
            P[k][m]=-sum(F[k][i]*inv[j,h] for h,i in enumerate(eq))
        layer(k)
        assert all(not F[k][i] for i in eq)
    W0=2 if a==14 else 1
    def form(i):
        T={}
        for k in range(D+1):
            for j,c in enumerate(F[k][i].coeffs()):
                if not c: continue
                assert j<=k and (k-j)%W0==0 and k%r==1
                T[(int((k-j)/W0),j)]=c
        return A.from_dict(T)
    w=(W0,1)
    R=[form(i) for i in alt]
    result=rankq(R,D,w,w,chi,r)
    orders=[min(dot(m,w) for m in f.monoms()) for f in R]
    goal={(True,True):(35,78,31,47),(True,False):(12,9,5,4),
          (False,True):(70,169,62,107),(False,False):(36,28,16,12)}
    print("boundary",a,v,orders, result, flush=True)
    assert result==goal[(a==14,bool(v))]
    assert orders==([15,17,17] if v else [5,5,5])

def orthogonal():
    K=(4*x-1)*(2240*x**3-6160*x*x+4004*x-715)
    assert series([x**0,x],9)[9]*65536==K
    assert series([x, x**0],9)[9][1]!=0 and K(0) and K.gcd(K.derivative())==1
    def tangent(k,d,j):
        return -2*d*sum(choose(d-1,m)*comb(m,(k-j)//2-m)*x**((k-j)//2-m)
                          for m in range((k-j+3)//4,(k-j)//2+1))
    v1,v3=[tangent(9,Q(1,4),j) for j in (1,3)]
    w1,w3=[tangent(17,Q(1,2),j) for j in (1,3)]
    assert (v1*w3-v3*w1).gcd(K//(4*x-1))==1
    assert (v1*w3-v3*w1)%(K//(4*x-1))==Q(391545,262144)*x*x-Q(665511,524288)*x+Q(1046045,4194304)
    # A potential zero slope at lambda=2 would invalidate the interpolation in EVEN28.
    def count(beta,at=0):
        f=sum(choose(beta,j)*choose(Q(1,2),9-j)*x**(9-j) for j in range(10))
        while f(at)==0:
            f=f//(x-at)
        assert f(0) and f(1) and f(2) and f.gcd(f.derivative())==1
        return f.degree()
    for a,D in limit29.items():
        b=29-a
        n=count(Q(b+1,4),int(a%4==0))
        assert n==((b+1)//4 if a%4 else a//4)
        m=(b+3)//2
        assert max(2*j+max(0,D+1-(1 if a%4 else 2)*j)+n-1 for j in range(m))<=36
    for a in (9,13,17):
        b=28-a
        assert count(Q(b+1,4))==(b+1)//4
    r,u=C.get(('r','u')).gens()
    for a in (10,12,14,16,18):
        b=28-a
        n=count(Q(b,4),int(b%4!=0))
        if b in (12,16):
            h=sum(choose(Q(b,4),j)*choose(Q(1,2),9-j)*2**(9-j) for j in range(10))
            assert h=={12:Q(13,32),16:Q(23,128)}[b]
        assert n==(b//4 if b%4==0 else a//4+1)
        m=(a+2)//2
        f,g=series([r,r*r/4+u],m+2)[-2:]
        assert (not f%u) and (not g%u) and (f//u).gcd(g//u).is_constant()
        I=2*m-4
        H=((1-x**m)*(1-x**(m-1)))//((1-x)*(1-x*x))
        assert H.degree()==I and H(1)==m*(m-1)//2

        costs=[]
        for i,k0 in mons((1,2),I):
            k=k0+1
            if a in (10,18):
                B=max(0,b+1-2*k)
                E=max(0,22-i-2*k-B)
                assert 2*k+B>b and i+2*k+B+E>21
                cost=2*i+3*k+2*B+E+n-1
            if a in (12,16):
                L,M=(18,23) if a==12 else (23,18)
                B=max(0,b+1-2*k)
                E=max(0,L+1-2*i-3*k)
                T=max(0,M+1-2*B-3*k)
                assert 2*k+B>b and 2*i+3*k+E>L and 2*B+3*k+T>M
                cost=2*i+3*k+2*B+E+T+n-1
            if a==14:
                B=max(0,20-2*k-i,15-2*k)
                assert 2*k+B>14 and 2*k+B+i>19
                cost=2*i+3*k+2*B+n-1
            costs.append(cost)
        assert max(costs)<=57
        print('ordinary',a,b,'roots',n,'fiber',H(1),'cost',max(costs),flush=True)
    for j in range(25):
        if j<=22: assert 80-3*j-6>0
        if j<=24 and j%2==0: assert 80-3*j-4*(3 if j<=6 else 0)>0
        if j<=12 and j%4==0: assert 80-5*j>=0
        if j<=21: assert 81-3*j-6>0
        if j<=23 and j%2: assert 81-3*j-4*(3 if j<=5 else 0)>0
        if j<=9 and j%4==1:assert 81-5*j>=0
    print("ordinary and symmetric Jacobian slopes, nonzero units and costs checked")

def monotest():
    for a in range(7,16):test31(a)
    for s in (32,33):
        for a in range(7,s//2+1):
            b=s-a
            q=C.get(('p',)).gens()[0]
            if s==32:
                t=endpoly(a,b,[q])
                f=root(t,19)
                d=f[17].gcd(f[18]).gcd(f[19])
                assert d and not sum(t)%d
            else:
                f=root([y*32/(32-i) for i,y in enumerate(binom(b-1))],19)
                assert any(f[17:20])
    print("all 32 and 33 sums with product >=168 verified")
def sum30(a,prime=1000033):
    from flint import nmod_mpoly_ctx,fmpz
    assert fmpz(prime).is_prime()
    v,u,t=C.get(('v','u','t')).gens()
    D=C.get(('u','t'))
    U,T=D.gens()
    n=nmod_mpoly_ctx.get(('u','t'),prime)
    P=endpoly(a,30-a,[t,u,v])
    S=root(P,19)
    F9=root(S,9)[9]
    assert F9.degrees()[0]==3 and all(i<3 or (j==0 and k==0) for i,j,k in F9.monoms())
    def coeff(f,l):
        return D.from_dict({(j,k):c for (i,j,k),c in f.to_dict().items()if i==l})
    def norm(f):
        # Determinant in the Q[U,T]-algebra Q[v]/(F9).
        g=[v**i*f%F9 for i in range(3)]
        assert all(h.degrees()[0]<3 for h in g)
        (a,b,c),(d,e,f),(h,i,j)=[[coeff(z,l)for l in range(3)]for z in g]
        return a*(e*j-f*i)+b*(f*h-d*j)+c*(d*i-e*h)
    def mod(f):
        return n.from_dict({m:int(c.p)*pow(int(c.q),-1,prime)%prime for m,c in f.to_dict().items()})
    G=[norm(s) for s in S[17:20]]
    A,B,H=map(mod,G)
    for k,(g,h) in enumerate(zip(G,[A,B,H]),17):
        assert g.degrees()==h.degrees() and all(2*i+j<=3*k for i,j in g.monoms())
    assert B.degrees()[0]==27
    R1=B.resultant(A,0)
    R2=B.resultant(H,0)
    assert R1.degrees()==(0,1377) and R2.degrees()==(0,1539)
    r=R1.gcd(R2).degrees()[1]

    dgt={8:18,10:9,11:15,12:15,14:12,15:15}
    if a not in dgt:
        assert r==0
        print("projection",a,"gcd 1",flush=True)
        return
    d=dgt[a]
    m=a+(-a)%4
    e=2+a-m
    t0=-Q(m,32)-e
    u0=Q(m*e,32)+comb(e,2)
    N=[g.compose(U+u0,T+t0) for g in G]
    lengths=[rankq([N[1],N[j]],d-1,(1,1))[-1] for j in [0,2]]
    G0=reduce(lambda h,k:h.gcd(k),[g.subs({'t':t0}) for g in G])
    assert G0 and G0.total_degree()>=1 and not (U-u0)**G0.total_degree()%G0
    sub={'u':u0,'t':t0}
    F0=reduce(lambda h,k:h.gcd(k),[g.subs(sub) for g in [F9,*S[17:20]]])
    assert F0.total_degree()==1 and not sum(P).subs(sub)%F0
    N0=0
    if not a%2:
        b=30-a
        H0=series([-x],9)
        z0=sum(choose(Q(b,4),i)*(-1)**i*H0[9-i] for i in range(10))
        c0=int(a%4==0)
        assert z0(c0)==0 and Q(b,32)-1-Q(31,16)*c0==t0
        while z0(c0)==0:z0=z0//(x-c0)
        assert z0.gcd(z0.derivative())==1
        N0=z0.degree()
    print("projection",a,"gcd degree",r,"local",lengths,"ordinary",N0,flush=True)
    assert min(lengths)+N0==r

weight6=[9,17,18,19,21,25]
def write_mod(f,p,filename,weight=1):
    with (own/filename).open('w',encoding='ascii') as out:
        print(p,6,file=out)
        for k,h in zip(weight6,f):
            vals=[]
            for m,c in h.to_dict().items():
                x=dot(m,range(1,len(m)+1))
                assert x<=k and (k-x)%weight==0
                v=int(c.p)*pow(int(c.q),-1,p)%p
                if v:vals.append((*m,v))
            print(k,len(vals),file=out)
            for t in vals:print(*t,file=out)
def quotient_p(a,b,bal):
    ps=C.get(tuple('p'+str(i) for i in range(1,34-a-b))).gens()
    p0=[ps[0]**0,*ps]
    if bal:
        mask=[q for u in binom(13) for q in (u,Q(0))]
    else:mask=binom(b-1)
    m=[]
    for j in range(len(ps)+1):
        m.append((32-j)*p0[j]-sum(m[j-k]*mask[k] for k in range(1,j+1)))
    out=[sum((m[k]*mask[j-k] for k in range(len(ps)+1) if 0<=j-k<len(mask)),ps[0]*0)/(32-j) for j in range(26)]
    assert out[:len(p0)]==p0
    return out
def readcheck(f,path,p=79):
    with path.open('r') as inp:
        assert list(map(int,next(inp).split()))==[p,6]
        for k,h in zip(weight6,f):
            wt,m=map(int,next(inp).split())
            assert wt==k
            d={}
            for _ in range(m):
                *v,a=map(int,next(inp).split())
                assert tuple(v)not in d and 0<=a<p
                d[tuple(v)]=a
            expect={m:int(c.p)*pow(int(c.q),-1,p)%p for m,c in h.to_dict().items()}
            assert {m:v for m,v in d.items() if v}=={m:v for m,v in expect.items() if v}
        assert not inp.read().strip()
def oldinputs(a):
    if a==14:
        c,d,u,v,g=C.get(('c','d','u','v','g')).gens()
        P=product([c**0,2*c,c*c+2*d,2*c*d+u,d*d+v],[q for y in binom(14) for q in (y,Q(0))][:-1])
        for j,z in enumerate(binom(13)):P[5+2*j]+=27*z*g/(27-2*j)
        fp='bal14.txt'
    else:
        P=endpoly(a,28-a,C.get(tuple('q'+str(i)for i in range(1,6))).gens())
        fp=f'{a}-{28-a}-79.txt'
    readcheck(poly6(P),own.parent/'tmp'/fp)
    print("original coefficients",fp,"verified",flush=True)

rank29={8:262,10:249,12:206,14:268,16:164,18:275,20:132}
rank28={9:(80,1558),13:(80,1704),17:(84,1801),10:(84,2006),12:(84,1734),14:(81,972)}
def rerank(a,s,p=79):
    import subprocess
    D,q=(51,rank29[a]) if s==29 else rank28[a]
    bal=(s,a)==(28,14)
    name=f"high_{s}_{a}_{p}.txt"
    P=quotient_p(s-a,a,bal)
    write_mod(poly6(P),p,name,1+bal)
    exe=own/'highrank.exe'
    args=[str(exe),str(own/name),str(33-s),str(D),str(1+bal),str(q)]
    print("rank",a,s-a,"reflected p_i",p,flush=True)
    out=subprocess.check_output(args,text=True,creationflags=subprocess.IDLE_PRIORITY_CLASS if os.name=='nt' else 0)
    print(out,flush=True)
    assert int(out.split()[-1])==q


def tests():
    # Univariate monic polynomial in each x_i over the earlier ring.
    # Their ideal has a known free-module basis over F_p[Z].
    from itertools import product as cartesian
    import subprocess
    for w0,D,p in [(1,80,79),(2,81,79),(1,51,223)]:
        ps=C.get(('u','v','w','h','k')).gens()
        W=[1,2,3,4,5]
        exps=[7,5,3,2,2]
        equations=[]
        for j,(d,y) in enumerate(zip(exps,ps)):
            coeff=Q(j+7)
            g=(y+y*0+(coeff if W[j]%w0==0 else 0))**d
            for i,z in enumerate(ps[:j]):
                for k in range(1,d+2):
                    if k*W[i]<=d*W[j] and (d*W[j]-k*W[i])%w0==0:g+=coeff*z**k
            equations.append((d*W[j],g))
        n=sum(dot(m,W)<=D and (D-dot(m,W))%w0==0 for m in cartesian(*(range(d) for d in exps)))
        # Add a redundant equation whose input weight is 25.
        v=equations[-1][1]*ps[-1]**3
        equations.append((25,v))
        name=own/f"ranktest{D}.txt"
        with name.open("w",encoding="ascii") as stream:
            print(p,len(equations),file=stream)
            for k,f in equations:
                terms=[[*m,int(c)%p] for m,c in f.to_dict().items() if int(c)%p]
                print(k,len(terms),file=stream)
                for row in terms:print(*row,file=stream)
        out=subprocess.check_output([str(own/'highrank.exe'),str(name),'5',str(D),str(w0),str(n)],
             text=True,creationflags=subprocess.IDLE_PRIORITY_CLASS if os.name=='nt' else 0)
        assert int(out.split()[-1])==n
        print("triangular ring",w0,D,p,"expected",n,"verified")

if __name__=='__main__':
    jobs=sys.argv[1:] or ['cover','sum30','chart29','chart28','balanced','boundary','ordinary']
    for name in jobs:
        if name=='cover':
            paircover()
            monotest()
        elif name=='sum30':
            for a in range(8,16):sum30(a)
        elif name=='chart28':
            for a in (9,10,12,13,16,17):local28(a)
        elif name=='chart29':
            for a in rank29:local29(a)
        elif name=='balanced':
            local14()
        elif name=='tests':tests()
        elif name=='ordinary':
            orthogonal()
        elif name=='boundary':
            for a in rank28:
                for u in (0,2):boundary(a,u)
        elif name=='original':
            for a in rank28:oldinputs(a)
        elif name=='rank29':
            for a in rank29:rerank(a,29,223)
        elif name.startswith('high_'):
            _,a,p=name.split('_')
            rerank(int(a),28,int(p))
        else:raise ValueError(name)
        print("OK",name,flush=True)
