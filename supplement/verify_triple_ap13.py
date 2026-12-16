"""Finite arithmetic progression direction, equal and unequal quadratic residues."""
from flint import nmod_poly as P
from verify_triple_d13 import roots

if not __debug__:
    raise RuntimeError('enable assertions')


def local():
    A=P([0,1],169)
    I=A**0
    def side(a,b):
        w=[I,13*A,a+91*A**2,b+13*A*a+455*A**3]+[I*0]*9
        for _ in range(13):
            for j in range(12,0,-1):
                w[j]-=A*w[j-1]
        return roots(w)
    def res(f):
        return P([int(i) for i in f],13)
    def diff(f):
        d=f-int(f[0])
        assert not res(d)
        return P([int(i)//13 for i in d],169)
    h,_=side(I,0)
    a=-diff(h[10])
    b=-diff(h[9])/10
    h,u=side(I+13*a,13*b)
    assert not h[9] and not diff(h[10])
    x=res(A)
    phi,psi,D=[res(diff(f)) for f in (u[5],h[11],u[6])]
    assert phi==-6*x**9-2*x**7+4*x**3
    assert psi==-3*x**11+2*x**9-6*x**7+x**5-2*x**3
    assert D==5*x**10+8*x**8+3*x**4
    assert int(phi(5))==12 and int(phi(-5))==1
    assert phi.gcd(D)==x**3
    for r in [0,5,-5]:
        f=phi-int(phi(r))
        v=psi-int(psi(r))
        assert f.gcd(v)==(x-r)**(2 if r else 3)
        assert f.gcd(psi**5-int(psi(r))**5)==(x-r)**(2 if r else 3)
        if r:
            cyc=1+x+x**2+x**3+x**4
            p=int(phi(r))-phi(r*x**4)
            v=int(psi(r))-x*psi(r*x**4)
            assert (2*v-(1+x)*p).gcd(cyc)==1
    # The third-order coefficient when both offsets reduce to zero
    assert ((-2)*10*x-4*5*(1+x)).gcd(1+x+x**2+x**3+x**4)==1
    assert res(u[6])==3 and res(h[12])==7
    assert (9+5*7)%13==5
    print("fixed h9,h10 local response and gcd checked")


def fourth():
    x=P([0,1],13)
    Y=x**2-1
    B=Y**4
    def p(s,i):
        return (B**2//(x-s)**i)%B
    even=-2*sum(4*s*p(s,5)+3*p(s,6) for s in [1,-1])
    phi=-2*sum(s*p(s,5) for s in [1,-1])
    odd=-sum(-2*p(s,5)+s*p(s,6) for s in [1,-1])
    assert even==6*Y**2 and int(phi[6])!=0
    assert odd==x**5-2*x**3+x
    assert int(odd[7])==0
    print("fourth root odd and even projections checked")



def different():
    from flint import nmod_mat
    x=P([0,1],13)
    Y=x**2-1
    B=Y**4
    S=B**2
    def col(f):
        g=f%S
        l,e=divmod(g,B)
        return [int(w[i]) for w,i in [(g,15),(g,14),(g,13),(l,3),(e,7),
                                    (l,1),(e,5),(e,3)]]
    T=lambda s,i:S**2//(x-s)**i
    basis=[T(1,9),T(-1,9),T(-1,10),x**13*Y**3,x**13]
    N=nmod_mat([col(b)[:5] for b in basis],13).transpose().inv()
    def correct(f):
        v=N*nmod_mat(5,1,col(f)[:5],13)
        add=[-int(q)%13 for q in v.entries()]
        r=col(f+sum(c*b for c,b in zip(add,basis)))
        assert not any(r[:5])
        return add[3:]+r[5:]
    wave=lambda s:-s*T(s,9)+8*T(s,10)
    G=-2*sum(wave(s)%S for s in (1,-1))
    assert G==9*Y**6
    def second(s):
        f=(x-s)**2
        mix=(G//f)/2-((wave(-s)//f)%S)
        return -14*T(s,12)+mix-((B//f)/4)*(G//B)
    assert correct(second(1))==[8,10,7,7,7]
    assert correct(second(-1))==[5,3,6,6,6]
    assert correct(-2*T(1,11))==[11,4,9,8,8]
    assert (11*4+8)%13==0 and (9*4+7)%13==4
    q=-81*(B//(x-1)**2)/4
    assert int(q[5])==5 and int(q[3])==3
    assert (2*9*4+5)%13==12
    print("unequal parameters, fifth gate checked")

if __name__=="__main__":
    local()
    fourth()
    different()

