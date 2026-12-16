"""Two split cubics at the finite triple position. See TRIPLE_D13.md.
All computations use exact polynomial arithmetic. No sampling of local solutions.
"""
from flint import nmod_poly as Poly, nmod_mat

if not __debug__:
    raise RuntimeError('enable assertions')


def roots(W):
    h, q = [[W[0]] for _ in range(2)]
    for source, dst in [(W,h), (h,q)]:
        for i in range(1,len(W)):
            dst.append((source[i]-sum(dst[j]*dst[i-j] for j in range(1,i)))/2)
    return h,q


def local(a, r):
    # coefficients of the centered product of degree sixteen
    I = a**0
    m = (3*a-2)/16
    w = [I]+[0*I]*12
    def mul(c,d=0):
        for k in range(12,0,-1):
            w[k]+=c*w[k-1]+(d*w[k-2] if k>=2 else 0)
    for _ in range(13):
        mul(-m)
    mul(a-m)
    mul(2*(a-1-m),(a-1-m)**2+r)
    return roots(w)


def droot(h,w):
    out = []
    for k in range(len(w)):
        out.append(w[k]/2-sum(h[i]*out[k-i] for i in range(1,k+1)))
        assert 2*sum(h[i]*out[k-i] for i in range(k+1))==w[k]
    return out


def polar():
    # mod 13^2 for universal identities, mod 13^3 for the constant in K
    p=169
    a=Poly([0,1],p)
    r=3*a**8*(a-6)
    h,q=local(a,13*r)
    small=lambda f: Poly([int(v) for v in f],13)
    def div13(f):
        assert not small(f)
        return Poly([int(v)//13 for v in f],13)
    x=small(a)
    J=-2*x**8*(x**2+5*x-2)
    K=-3*x**8*(x-1)**3
    assert not h[9] and div13(h[10])==J and div13(h[11])==K
    assert small(q[5])==5 and small(q[6])==-5 and small(h[2])==2
    hp,_=local(a,13*(r+1))
    assert [div13(hp[i]-h[i]) for i in (9,10,11)]==[7,11,8]
    assert 7*(-4)%13==11 and 7*3%13==8
    assert J.gcd(K).degree()==8
    assert (J-5).gcd(x**5-1)==x-1
    assert (J-5).gcd(K)==x**3-3*x**2+3*x-1
    assert (J-5-2*(x-1)**3)%((x-1)**4)==0
    a=Poly([1],13**3)
    h,_=local(a,a*481)
    assert not h[9] and h[10]==1755 and h[11]==4*169 and h[12]==1326
    assert 1326//13%13==11
    print("centered roots, separations and H11/169 at one checked")


def jets(a,b,A):
    # At fixed a=W2, b=W3 take the first two moments of the endpoint motion.
    z=Poly([0,1],13)
    w=1+a*z**2+b*z**3
    aslist=lambda f:[z**0*int(f[i]) for i in range(12)]
    h,q=roots(aslist(w))
    cols=[]
    for f in [z**2,z**3,-z**4*(1-A*z)**12,12*z**5*(1-A*z)**11]:
        dh=droot(h,aslist(f))
        dq=droot(q,dh)
        cols.append([int(y[0]) for y in [dq[5],*dh[9:12]]])
    return [int(nmod_mat([c[:d] for c in cols[:d]],13).det()) for d in (3,4)]


def odd():
    assert jets(4,2,9)==[11,1]
    assert jets(4,2,8)==[0,0]  # already excluded by the sigma estimate
    assert jets(1,0,5)==[5,3] and jets(1,0,-5)==[8,10]
    assert jets(1,0,0)==[0,0]  # Do not apply the argument to this case.
    print("two odd moment determinants checked")


def replay_input():
    # Univariate encoding of (Z/169)[t,l]/(t^13,l^5-1).
    # Full degree-32 inputs. Work with descending coefficients.
    def one(v):return Poly([v],169)
    def mul(a,b):
        c=a*b
        return Poly([int(c[i])+int(c[i+5]) if i%10<5 else 0
                     for i in range(125)],169)
    def product(a,b):
        out=[one(0)]*(len(a)+len(b)-1)
        for i,f in enumerate(a):
            for j,g in enumerate(b):
                if f and g:out[i+j]+=mul(f,g)
        return out
    def root(p):
        a=[one(1)]
        for k in range(1,len(p)//2+1):
            a.append((p[k]-sum(mul(a[i],a[k-i]) for i in range(1,k)))/2)
        return a
    def side(s):
        t=Poly([0]*(10+(s<0))+[1],169)
        center=t/16
        y=[one(1),(-one(1)-center)*s]
        p=y
        for _ in range(12):p=product(p,y)
        p=product(p,[one(1),y[1]+s*t])
        f=product(y,y)
        f[2]+=mul(mul(t,t),26*(t-one(1)))
        return product(p,f)
    p=product(side(1),side(-1))
    S=root(p)
    B=root(S)
    G=[s-v for s,v in zip(product(S,S),p)]
    def extract(row,i,j,m):
        vals=[int(w[10*i+j]) for w in reversed(row)]
        assert all(v%m==0 for v in vals)
        return Poly([v//m for v in vals],13)
    x=Poly([0,1],13)
    Y=x*x-1
    data=[]
    for j in range(5):
        g=extract(G,10,j,13)
        assert g==(4*Y**6 if j==0 else 0)
        b=extract(B,2,j,1)
        data.append(extract(G,12,j,13)-b*(4*Y**2))
    return data

def gate():
    x=Poly([0,1],13)
    Y=x*x-1
    S=Y**8
    B=Y**4
    def col(f):
        g=f%S
        l,e=divmod(g,B)
        return [int(w[i]) for w,i in [(g,15),(g,14),(g,13),(l,3),(e,7),
                                    (l,4),(l,2),(l,1),(e,6),(e,5),(e,3)]]
    def P(i):
        return S**2//(x-(1 if i>0 else -1))**abs(i)
    tilt=x**13*Y**3
    gamma=x**13
    def odd2(f):
        c=col(f)
        return [(c[3]+2*c[2]+11*c[0])%13,c[4]]
    assert odd2(tilt)==[2,1] and odd2(gamma)==[6,7]
    assert int(nmod_mat([odd2(tilt),odd2(gamma)],13).det())==8
    basis=[P(9),P(-9),P(-10),tilt,gamma]
    N=nmod_mat([col(b)[:5] for b in basis],13).transpose().inv()
    def correct(f):
        v=N*nmod_mat(5,1,col(f)[:5],13)
        add=[-int(q)%13 for q in v.entries()]
        r=col(f+sum(c*b for c,b in zip(add,basis)))
        assert not any(r[:5])
        return add[3:]+r[5:]
    assert correct(P(10))==[0,0,10,6,0,0,0,0]
    assert correct(P(11))==[1,11,3,4,2,0,9,9]
    assert correct(P(-11))==[1,11,0,3,2,0,9,9]
    # Next order. Keep S2*tail and the tail from the product of opposite sides.
    wave=lambda s:s*P(9*s)+5*P(10*s)
    g0=-2*sum(wave(s)%S for s in (1,-1))
    assert g0==4*Y**6
    l0=g0//B
    assert l0==4*Y**2
    def second(s):
        f=(x-s)**2
        mix=2*(g0//f)-4*((wave(-s)//f)%S)
        return -2*11*P(12*s)+mix-(B//f)*l0
    def take(v):
        return [v[i] for i in (0,1,4,6,7)]
    assert take(correct(-2*P(11)))==[11,4,9,8,8]
    assert take(correct(second(1)))==[7,12,11,11,11]
    assert take(correct(second(-1)))==[6,1,2,2,2]
    assert [take(correct(f)) for f in replay_input()]==[
        [1,11,12,9,9],[0]*5,[12,2,1,4,4],[0]*5,[0]*5]
    q=-16*(B//(x-1)**2)
    assert int(q[5])==7 and int(q[3])==12
    assert (8*9)%13==7 and (8*11+7)%13==4
    assert (4*(1-x)**13+(24*x-2*(1+x))*10*(1-x*x)).gcd(
        1+x+x**2+x**3+x**4)==1
    print("two final gate expansions, transverse determinant, cyclotomic gcd checked")


if __name__=="__main__":
    polar()
    odd()
    gate()

