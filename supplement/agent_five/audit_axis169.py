"""Finite-origin high and boundary charts. Frobenius expansion and exact ideal membership over F13."""
from flint import ctx,nmod_mpoly_ctx as Ring,nmod_mat
from itertools import combinations
from functools import lru_cache
from math import comb
ctx.threads=1
if not __debug__:raise RuntimeError("assertions required")

def conv(P,Q,i):
    return sum((P[k]*Q[i-k]for k in range(max(0,i+1-len(Q)),min(i+1,len(P)))),0*P[0])
def multiply(P,Q,n):
    return [conv(P,Q,k) for k in range(n+1)]
def series_exp(P,k,n):
    T=[P[0]]
    for _ in range(k):T=multiply(T,P,n)
    return T
def full(P):
    # Over char.13, P^(1/2)=P^7*(P^13)^(-1/2); P^(1/4)=P^10 mod t^10.
    I=P[0];o=0*I
    S=series_exp(P,7,16)
    for i in range(13,17):S[i]-=P[1]**13*S[i-13]/2
    B=series_exp(P,10,8)
    assert multiply(S,S,16)==P[:17] and multiply(B,B,8)==S[:9]
    J=[conv(B,B,j)-S[j] for j in (9,10,11,12,13)]
    j=[J[1],J[2],J[4]-B[1]*J[3]/2]
    G=[conv(S,S,k)-P[k]for k in range(17,26)]
    return finish(B,J[0],j,G)
def finish(B,F9,j,G):
    L=[]
    for k in range(6):L.append(G[3+k]-conv(B,L,k))
    assert multiply(B,L,5)==G[3:]
    return {9:F9,17:G[0],18:G[1],19:G[2],21:L[1]-B[1]*L[0]/2,25:L[5],20:L[0],22:L[2],23:L[3],
            10:j[0],11:j[1],13:j[2],3:B[3],5:B[5],1:B[1],2:B[2]}
@lru_cache(None)
def form(edge):
    R=Ring.get(('b','c','d','e','f','H'),13)
    b,c,d,e,f,h=R.gens()
    N=[b**0,b*0,b,c,d,e,f]
    P=N+[0*c]*25
    if edge:
        for i,p in enumerate(N):P[i+13]=h*p
    Y=full(P)
    assert Y[1]==0 and Y[2]==b/4 and Y[3]==c/4 and Y[5]==e/4-3*b*c/16
    return R,Y
def step(chart,edge,b0):
    R,Y=form(edge)
    b,c,d,e,f,h=R.gens()
    T=Ring.get(('f','d','s','r','u'),13,ordering='degrevlex')
    F,D,S,V,U=T.gens()
    I=F**0
    def cv(p,odd):
        a={}
        for (ib,j,k,l,m,n),v in p.to_dict().items():
            if not b0 and ib:continue
            if chart=='e' and j:continue
            v=int(v)
            assert (j+l+n)%2==odd
            t=(m,k,l if chart=='c'else 0,(j+l+n)//2,n)
            a[t]=(a.get(t,0)+v)%13
        return T.from_dict(a)
    vals={k:cv(p,k%2)for k,p in Y.items()}
    vals[13]=cv(Y[13]-c*Y[10],1)
    vals['q2']=cv(2*Y[23]-Y[3]*Y[20],1)
    vals['q3']=cv(-7*c*Y[22]/4+(b*c/4-Y[5])*Y[20],1)
    vals['high']=cv(Y[21]-7*c*Y[18]/12,1)
    vals['edge']=cv(2*Y[23]-27*c*Y[20]/16,1)
    res=V
    if chart=='c':
        assert vals[9]==20*V+vals[9].subs({'r':0})
        res=-vals[9].subs({'r':0})/20
        vals={k:p.compose(F,D,S,res,U)for k,p in vals.items()}
    return vals,(F,D,S,res,U)

def term(P):
    return P.monoms()[0]
def mon(r,m):
    return r.from_dict({tuple(m):1})
def reduce(P,G):
    while P:
        Q=P
        for h in G:
            u,v=divmod(P,h)
            if u:
                assert u*h+v==P
                P=v
                if not P:return P
        if P==Q:return P
    return P
def gb(F):
    import heapq
    G=[];q=[]
    def add(p):
        p=reduce(p,G)
        if not p:return
        p=p/int(p.leading_coefficient())
        x=term(p)
        for j,b in enumerate(G):
            y=term(b)
            if all(not a*i for a,i in zip(x,y)):continue
            m=tuple(max(a,i)for a,i in zip(x,y))
            heapq.heappush(q,(sum(m),m,j,len(G)))
        G.append(p)
    for f in F:add(f)
    used=set()
    while q:
        w,m,i,j=heapq.heappop(q)
        used.add((i,j))
        if any(k!=i and k!=j and (min(i,k),max(i,k))in used and (min(j,k),max(j,k))in used
               and all(a<=b for a,b in zip(term(G[k]),m)) for k in range(len(G))):continue
        def mul(h):return h*mon(h.context(),[b-a for a,b in zip(term(h),m)])
        add(mul(G[i])-mul(G[j]))
        if len(G)>90:raise RuntimeError("chart too large")
    return G
def unit(F,targets):
    G=gb(F)
    for p in targets:
        v=reduce(p,G)
        for _ in range(4):
            if not v:break
            v=reduce(v*v,G)
        assert not v
    return len(G)
def test_outer():
    for B in (0,1):
        for chart in ('c','e'):
            Y,(f,d,s,r,u)=step(chart,False,B)
            targets=[d-9*B,f-B,Y[18]]+([r]if B or chart=='c' else [])
            if chart=='e':
                print("outer",B,chart,unit([Y[k]for k in (9,17,21)],targets))
                continue
            for k in ('high','q2','edge'):
                labels=[9,17,'high',11,13]if k=='high' else [9,17,18,21,k]
                required=[Y[20]]if k=='edge'else [r*(r-11),d-9-r/11,f-1-5*r/11,r*(s-7)]if k=='q2'and B else targets
                print("outer",B,chart,k,unit([Y[j]for j in labels],required))
def test_edge():
    for B in (0,1):
        for chart in ('c','e'):
            Y,(f,d,s,r,u)=step(chart,True,B)
            H=[Y[k]for k in (9,17,18,21)]
            v=r*u*Y[25]
            if chart=='c':
                assert Y[13]==6*u+Y[13].subs({'u':0})
                u0=-Y[13].subs({'u':0})/6
                print("boundary",B,chart,"large",unit([p.compose(f,d,s,r,u0)for p in H+[Y[11]]],[v.compose(f,d,s,r,u0)]))
                G=gb(H+[Y['q2'],Y['q3']])
                assert not reduce(Y[20]**2,G)
                print("boundary",B,chart,"small",len(G))
            else:
                assert Y['q3']==-Y[20]/4
                print("boundary",B,chart,"large",unit(H+[Y[11],Y[13]],[v]))
            print("boundary",B,chart,"L4=0",unit(H+[Y['q2'],Y[20]],[v]))
from flint import fmpq_poly as Poly
from fractions import Fraction
def red(q):
    a=Fraction(str(q))
    return a.numerator*pow(a.denominator,-1,13)%13
z=Poly([0,1]); I=Poly([1]); O=Poly([0])
def small(f):return f.truncate(12)
def prod(P,Q,k):
    return small(sum((P[j]*Q[k-j]for j in range(max(0,k+1-len(Q)),min(len(P),k+1))),O))
def binomial(p,d,k):
    y=[I]+[O]*d
    q=y[:]
    u=[O]+p[1:d+1]
    b=I
    for i in range(1,d+1):
        q=[prod(q,u,j)for j in range(d+1)]
        b=b*(1-k*(i-1))/(k*i)
        y=[a+b*x for a,x in zip(y,q)]
    return y
def quotient(v,j):
    f,r=divmod(v,z**j)
    assert not r
    return f
def system(params):
    a,b,c,d,f,g,t=params
    m=[I,z*z*a,z*b,z*c,z*d,I,z*f]
    p=[z*z*x for x in m]+[O]*26
    # Exact identity 13 = t*z^10. The gamma coefficient at degree thirteen stays 924.
    for i in range(1,13):
        for r,x in enumerate(m):p[26-2*i+r]+=x*t*z**(i-1)*(comb(13,i)//13)*(-1)**(13-i)
    for j in range(13):
        v=924*I if j==6 else t*z**(4+j)*comb(12,j)*(-1)**(12-j)/(2*j+1)
        p[31-2*j]+=z**3*g*v
    P=[quotient(x,2)for x in p[:17]]
    S=binomial(P,16,2)
    B=binomial(P,8,4)
    assert all(prod(S,S,j)==small(P[j])for j in range(17))
    assert all(prod(B,B,j)==small(S[j])for j in range(9))
    F9=prod(B,B,9)-S[9]
    G=[small(z*z*prod(S,S,j)-p[j])for j in range(17,26)]
    L=[]
    for k in range(6):L.append(G[k+3]-prod(B,L,k))
    H=L[:4]
    a,c=m[1],m[3]
    h=B[1]/2
    T2=small(2*H[3]+(B[1]-2*a)*H[2]+(a*(B[2]-h*h)-B[3])*H[0])
    Q=[small(prod(H,H,k)-B[k]*H[0]*H[0])for k in range(6)]
    T3=small(Q[5]-h*Q[4]-(c-h*m[2])*Q[2])
    return [quotient(v,n)for v,n in zip([F9,G[0],G[1],G[2],L[1]-h*L[0],L[5],T2,T3],(1,3,3,3,3,2,3,4))]
def jet():
    base=[9,0,11,0,0,0,4]
    point=[v*I for v in base]
    y=system(point)
    assert not any(red(r[0])for r in y)
    J=[]
    for j in range(7):
        t=system([q+z*(j==k)for k,q in enumerate(point)])
        J.append([red(u[1]-v[1])for u,v in zip(t,y)][:7])
    J=nmod_mat(J,13).transpose()
    assert J.det()==9
    print("Characteristic-zero first Jacobian reduced mod13",J.det())
    table=[]
    for n in range(1,6):
        y=system(point)
        b=nmod_mat(7,1,[red(p[n])for p in y[:7]],13)
        row=list(map(int,(-J.inv()*b).entries()))
        point=[p+r*z**n for p,r in zip(point,row)]
        table.append(row)
    rows=system(point)
    assert table==[[0,0,0,0,9,0,0],[0,0,0,8,0,3,0],[0,7,0,0,0,0,0],[0]*7,[8,0,6,0,0,0,10]]
    assert all(not red(q[j])for q in rows[:7]for j in range(6))
    assert [red(rows[7][j])for j in range(6)]==[0,0,0,0,0,11]
    print("Five layers from rational input, last residue",red(rows[7][5]))
def check_edge():
    R,Y=form(True)
    b,c,d,e,f,H=R.gens()
    def at(v):return v.compose(b,b*0,b*b/4,b*0,f,H)
    assert Y[17].subs({'c':0,'e':0})==5*H*(b*b+9*d)
    assert at(Y[18])==f*(b**3+9*f)*(b**3+11*f)
    assert at(Y[25])==8*H*f*f and at(Y[13])==6*H
    from itertools import permutations
    for r,val in [(10,11),(7,8)]:
        sub={'b':1,'c':0,'d':10,'e':0,'f':r}
        J=[[Y[k].derivative(i).subs(sub)for i in (1,2,3,4)]for k in (9,17,18,21)]
        assert not any(Y[k].subs(sub)for k in (9,17,18,21))
        D=0*H
        for p in permutations(range(4)):
            v=H**0
            for j in range(4):v*=J[j][p[j]]
            D+=(-1)**sum(1 for i,j in combinations(range(4),2)if p[i]>p[j])*v
        assert D==val*H
    print("Boundary centered parity chart and Jacobians OK")
def check_generic():
    T=Ring.get(('a','b','c','d','e','f'),13)
    a,b,c,d,e,f=T.gens();I=a**0;zero=0*a
    M=[I,a,b,c,d,e,f]
    Y=full(M+[zero]*25)
    def base(v):return v.subs({'a':0,'b':0,'c':0,'d':0,'e':1,'f':0})
    J=[Y[9],Y[17],Y[11]-a*Y[10],Y[13]-(c-a*b/8)*Y[10]]
    assert nmod_mat([[int(base(v.derivative(k))(0,0,0,0,0,0))for k in (3,1,5,2)]for v in J],13)==nmod_mat(
        [[2,0,0,0],[0,6,0,0],[0,0,2,0],[0,0,0,4]],13)
    x=(a,8*a*a,9*a**3+7*a**13,6*a**4,I,11*a+5*a**6)
    assert [v.compose(*x)%a**14 for v in J+[Y[18],Y[21]]]==[zero]*4+[a**13,zero]
    def extract(P):
        return [P[k]for k in (18,21,25,20,22)]+[2*P[23]+(P[1]-2*a)*P[22]+(a*(P[2]-P[1]**2/4)-P[3])*P[20]]
    target=[
      [0,0,9*a,0,0,0],
      [0,0,11*a**3+7*a*b+11*c,0,6,5*a],
      [0,9*a,3*a**3*b+9*a*a*c+9*a*b*b+9*a*d+9*b*c+3*e,4,11*a*a+3*b,6*a**3+8*a*b+5*c],
      [3,7*a*b+3*c,None,3*b,None,12*a**3*b+12*a*a*c+11*a*b*b+3*a*d+6*b*c+6*e]]
    for m in range(1,5):
        P=M+[zero]*25
        for i,q in enumerate(M):P[26-2*m+i]+=q/m
        val=[u-v for u,v in zip(extract(full(P)),extract(Y))]
        for u,v in zip(val,target[m-1]):
            if v is not None:assert u==v
    eqs=[Y[9],Y[17],Y[18],Y[19],Y[21],Y[25],Y[20],Y[22],2*Y[23]+(Y[1]-2*a)*Y[22]+(a*(Y[2]-Y[1]**2/4)-Y[3])*Y[20]]
    vals=[[0,0,0,0,2,0,0],[0,0,6,0,0,0,0],[0,0,0,6,0,0,0],[0,0,0,0,6,0,0],
          [0,12,0,0,0,0,6],[12,0,0,0,0,8,0],[8,0,0,0,0,6,0],[0,0,3,0,0,0,0],[0,0,0,4,0,0,0]]
    assert all([base(y)]+[base(y.derivative(i))for i in range(6)]==[v*I for v in row]for y,row in zip(eqs,vals))
    x,h=a,b
    C0=-x/2
    p=9*x*h+11*x*C0+3*x+12
    t=4*C0+5*x*h+5*x*C0+6*x
    q=(8+4*x)*(7*6*x*C0+8+4*x)
    assert 5*p-9*t==4*(2*x*x+11*x+2) and (5*p-9*t).gcd(q)==x+9
    assert p.subs({'a':4})==10*b+1
    # Independent isolated cubic coefficient from D^24 / D^26 mod x^13.
    U=Ring.get(('x','c'),13)
    X,C=U.gens()
    D=X**3+X/2+C/2
    v=(D**24)%(C*C-11)
    V=U.from_dict({q:r for q,r in v.to_dict().items()if q[0]<=12})
    assert not ((D**2*V-((C/2)**26))%X**13)%(C*C-11)
    assert (V[11,1]*I)==10*((I*11/4)**13)
    print("Exact column increments and large e-branch jet to order 13 OK")
def check_triple():
    from flint import nmod_poly
    X=nmod_poly([0,1],13)
    Y=X**2-1
    def pair(k,b):
        f,g=divmod(Y**16,(X-1)**k)
        v,u=divmod(Y**16,(X+1)**k)
        assert not g and not u
        return f+b*v
    C=[pair(9,1),pair(10,-1),pair(9,-1),pair(10,1),X**13*Y**3,X**13,X**8*Y**3/4]
    R=[[int((-p%Y**8)[i])for i in (15,14,13,11)]for p in C]
    assert R==[[8,0,9,12],[6,0,0,4],[0,8,0,0],[0,1,0,0],[11,0,7,11],[0,0,12,0],[0,3,0,0]]
    assert nmod_mat([R[i]for i in (0,2,4,5)],13).det()
    assert nmod_mat([[R[j][k]for k in (0,3)]for j in (0,1)],13).det()
    # Direct rational square-root expansion through s^4, no recurrence.
    for w,a,c,r in [(3,4,3,1),(9,1,10,4)]:
        assert (a-w*c-12*(1-w*w))%13==0 and (2*a-2*c+1-w)%13==0
        first=[I,-3*I,3+a*z,-1+(1-a)*z]
        second=[I,3*I,3+c*z,1+(c-w)*z]
        m=[prod(first,second,j)for j in range(7)]
        S=binomial(m+[O]*10,16,2)
        V=prod(S,S,21)-prod(S,S,17)*3/2
        assert [red(V[i])for i in range(5)]==[0]*4+[r]
    print("Two triple-root ranks and fourth-order residuals 1,4 OK")
check_generic();check_triple();check_edge()
jet();test_outer();test_edge()

