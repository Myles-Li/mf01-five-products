"""Audit the 19 equations from ordinary generating functions over F_13.
No use of the downward solver or the square-root recurrence in this construction.
"""
from flint import nmod_mpoly_ctx, ctx
ctx.threads=1
if not __debug__:
    raise RuntimeError("Enable assertions")


def independent():
    R=nmod_mpoly_ctx.get(tuple("ypabcdfvug"),13)
    y,p,a,b,c,d,f,v,u,g=R.gens()
    I=p**0
    def cut(F,n):
        return R.from_dict({m:r for m,r in F.to_dict().items() if m[0]<=n})
    def at(F,i):
        return R.from_dict({(0,)+m[1:]:r for m,r in F.to_dict().items() if m[0]==i})
    def th(F):
        return y*F.derivative(0)
    def pw(F,k,n):
        mask=I
        while k:
            if k%2:
                mask=cut(mask*F,n)
            k//=2
            if k:
                F=cut(F*F,n)
        return mask

    # For exponents below 13 use 2*7=1 and 4*10=1 in F_13.
    h=I+a*y+b*y**2+c*y**3+d*y**4+f*y**5
    B=pw(h,7,5)
    Z=pw(h,10,3)
    q=at(Z,1)
    assert q==a/4 and cut(Z*Z-B,3)==0
    Q=Z*Z-B
    K=at(Q,5)-q*at(Q,4)
    D=cut(y*p*Z*B,6)
    def operator(W,E):
        return (6*W-th(W))*(1-E)-W*th(E)
    def low():
        W=cut(h*h,7)
        # 1/h equals h^12 to this precision.
        return cut(pw(h,12,7)*cut(operator(W,D),7),7)
    k=-at(low(),5)/2
    D+=cut(k*y**5*B,6)
    h+=y**6*at(low(),6)/6
    h+=y**7*at(low(),7)/8
    C=low()
    assert C==cut(C,4)
    W=cut(h*h,7)
    P=W*(1-u*y**13)-g*y**19
    H=pw(P,85,16)                      # 2*85=1+13^2
    B=pw(W,10,8)
    Q=Z*Z-B
    assert K==at(Q,5)-q*at(Q,4)
    assert cut(H*H-P,16)==0 and cut(H-h,7)==0 and cut(B*B-H,8)==0
    G=cut(H*H-P,25)
    J=cut(B*B-H,11)
    eq=[at(W,7)-v,at(J,9)]
    F=G-g*y**19*D
    eq+=[at(F,i)for i in range(17,26)]

    # (theta+6)(Y/W) = (6W-theta W-HC)/W^2.
    V=cut(6*W-th(W)-H*C,14)
    U=cut(pw(W,167,14)*V,14)
    assert not at(U,7) and not cut(U*W**2-V,14)
    Y=cut(W*sum(y**i*at(U,i)/(6+i)for i in range(15)if i!=7),14)
    Y-=at(Y,7)*y**7*W
    assert not at(Y,7) and cut(Y,6)==D
    assert operator(W,y**7*W)==operator(W,0*y)
    E=operator(W,Y)-H*C
    assert not cut(E,14)
    eq+=[at(E,i)for i in range(15,21)]
    eq.append(v*at(H,16)-g*at(C,4))

    # Eliminate R7 using v R7 = -Y14.  Do not assume K nonzero.
    Dfull=y*B*(p*Z+k*y**4)
    assert cut(Dfull,6)==D
    proj=v*(Y-Dfull)-at(Y,14)*y**7*W
    eq.append(K*(at(proj,7)*at(J,11)-at(proj,8)*at(J,10)))
    out=[]
    for F in eq:
        assert all(m[0]==0 for m in F.monoms())
        out.append({m[1:]:int(r) for m,r in F.to_dict().items()})
    return out


def check():
    fresh=independent()
    from double168 import system,write13,HERE,wt,weights
    original=system()
    assert len(fresh)==len(original)==19
    for i,(F,G)in enumerate(zip(fresh,original)):
        assert F=={m:int(r) for m,r in G.to_dict().items()},i
    path=HERE/"double168.in"
    write13(str(path),original,wt)
    with path.open() as source:
        assert source.readline().split()==["13","19"]
        for i,F in zip(weights,fresh):
            degree,n=map(int,source.readline().split())
            assert (degree,n)==(i,len(F))
            terms={}
            for _ in range(n):
                *m,c=map(int,source.readline().split())
                assert len(m)==8 and 0<c<13
                # The omitted coordinate is p, with weight one.
                xp=degree-sum(a*b for a,b in zip(m,(1,2,3,4,5,7,13,19)))
                assert xp>=0
                terms[(xp,*m)]=c
            assert F==terms
        assert not source.read().strip()
    print("19 input equations and serialized exponents verified,",sum(map(len,fresh)),"nonzero terms.")


if __name__=="__main__":
    check()
