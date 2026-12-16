"""Centered leading odd coefficients p1=p3=0 in the (13,13) family."""
from hard_family import high
from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq,ctx
ctx.threads=1
def reduced(usef=True):
    R,P,F=high()
    a,b,c,t,_,f,g=R.gens()
    H=fmpq_mpoly_ctx.get(('a','t','c','u'))
    G=[]
    for i,h in enumerate(F):
        if usef:
            y=h.compose(a,7*a*a/8-(a+fmpq(32,23))*t,c,0*a,0*a,f,f*t)
        else:
            y=h.compose(0*a-fmpq(32,23),a,c,0*a,0*a,0*a,f)
        if i!=2:
            assert not y%f
            y=y//f
        assert all(B==E==J==0 and l%2==0 for (A,B,C,T,E,l,J) in y.monoms())
        G.append(H.from_dict({(A,T,C,l//2):v for (A,B,C,T,E,l,J),v in y.to_dict().items()}))
    assert not G[0]
    return H,G[1:]
def elim(f,g,i):
    return f.resultant(g,i)
def univar(f,i=0):
    assert all(e[i]==sum(e) for e in f.monoms())
    vals={t[i]:v for t,v in f.to_dict().items()}
    return fmpq_poly([vals.get(j,0) for j in range(f.degrees()[i]+1)])
def reduce_c2(F):
    P,Q,R,S,T=F
    a,t,c,u=P.context().gens()
    def rem(h):
        while h.degrees()[2]>=2:
            n=h.degrees()[2]
            b=h.context().from_dict({(i,j,k-2,l):v for (i,j,k,l),v in h.to_dict().items() if k==n})
            h+=8*b*P/3
        return h
    return P,rem(Q),rem(R),rem(S),rem(T)
def cramer(H,F):
    a,t,c,u=H.gens()
    def collect(h):
        x=h.derivative(2)
        y=h.derivative(3)
        z=h-x*c-y*u
        assert all(max(g.degrees()[2:])<=0 for g in [x,y,z])
        return x,y,z
    P,Q,R,S,T=reduce_c2(F)
    x,y,z=collect(R)
    S2=Q-S*(Q.derivative(2).derivative(3)*16/5)
    m,n,s=collect(S2)
    D=x*n-m*y
    C=s*y-z*n
    U=m*z-s*x
    def clear(h):
        k=max(t[2]+t[3] for t in h.monoms())
        return sum(a**i*t**j*C**r*U**l*D**(k-r-l)*q for (i,j,r,l),q in h.to_dict().items())
    return (P,Q,R,S,T),(x,y,z,m,n,s),(D,C,U),tuple(clear(h) for h in (P,S,T))
if __name__=='__main__':
    H,F=reduced()
    y,linear,mins,polys=cramer(H,F)
    for f in y:print('rem',f.degrees(),len(f))
    for f in linear:print('linear',f.degrees(),len(f))
    for f in mins+polys:print('Cramer degree and length',f.degrees(),len(f))
    H,F=reduced(False)
    for f in F:print(f.degrees(),len(f),str(f)[:170])

