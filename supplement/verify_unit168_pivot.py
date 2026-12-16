"""Full extension-field checks at s4=s5=0, v*g nonzero."""
from finite168_pivot import chart,tests
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly,nmod_mpoly_ctx
if not __debug__:raise RuntimeError("assertions required")

def factors_b(q):
    assert q and max(q.degrees()[i]for i in(0,1,3,4))<=0
    p=nmod_poly([int(q.to_dict().get((0,0,j,0,0),0))for j in range(q.degrees()[2]+1)],13)
    a,L=p.factor()
    h=nmod_poly([int(a)],13)
    for v,n in L:h*=v**n
    assert p==h
    return [v for v,_ in L]

def image(q,K,x,var=1,C=None):
    # First reduce in b, the generator of K. Optional substitution for c.
    v=x*0
    for (i,j,l,m,n),w in q.to_dict().items():
        assert not m and not n
        a=K(int(w))*K.gen()**int(l)
        if var==1:
            assert not i
            v+=x**int(j)*a
        else:
            v+=x**int(i)*(a*C**int(j))
    return v
def strip(q,K):
    assert q
    while not q%K:q=q//K
    return q
def run():
    R,(X,Y,Z),(num,den),F,*_=chart()
    t,c,b,u,r=R.gens()
    K=c*c+2*b**3
    U,V,W=[strip(X.resultant(h,0),K)for h in (Y,Z,Y+Z)]
    m=U.resultant(V,1).gcd(U.resultant(W,1))
    A=[(h-h.subs({'t':0}))//t for h in (X,Y,Z)]
    assert all(not h.subs({'t':0})%K for h in (X,Y,Z))
    T=[A[0].resultant(h,0) for h in A[1:]]
    n=K.resultant(T[0],1).gcd(K.resultant(T[1],1))
    assert m.degrees()[2]==203 and n==1
    print('two b-polynomials',m.degrees()[2],n.degrees()[2])
    counts=[]
    for name,poly,eq in [('reg',m,(U,V,W)),('special',n,(K,*T))]:
        for h in factors_b(poly):
            from flint import fmpz_mod_poly_ctx
            L=fq_default_ctx(modulus=fmpz_mod_poly_ctx(13)([int(y)for y in h.coeffs()]),var='b',fq_type='FQ_NMOD')
            assert sum((L(int(z))*L.gen()**i for i,z in enumerate(h.coeffs())),L(0))==0
            x=fq_default_poly_ctx(L).gen()
            a,d,e=[image(q,L,x)for q in eq]
            g=a.gcd(d).gcd(e)
            assert g
            g=strip(g,x)
            if name=='reg':
                y=image(K,L,x)
                g=strip(g,y.gcd(g)) if y.gcd(g).degree()>0 else g
            print(name,h.degree(),str(h) if h.degree()==1 else '',g.degree(),flush=True)
            if g.degree()<=0:continue
            assert g.degree()==1
            C=-g[0]/g[1]
            def A0(p):return image(p,L,x,0,C)
            roots=strip(A0(X).gcd(A0(Y)).gcd(A0(Z)),x)
            print('  t',roots.degree(),flush=True)
            if roots.degree()==0:continue
            assert roots.degree()==1
            T0=-roots[0]/roots[1]
            def value(p):return A0(p)(T0)
            assert value(den)!=0 and T0!=0 and C!=0
            U0=value(num)/value(den)
            g19=value(F[19].subs({'u':0}))+U0*value(F[19].derivative(3))
            assert F[19].degrees()[3]<=1
            b0=L.gen()
            M=[L(1),L(0),b0,C,b0*b0/4,b0*C/2,-b0**3-7*C*C-(b0+3)*T0+C*C/4]
            gamma13=(U0-2)**13*sum((a**13*(U0-1)**(6-i) for i,a in enumerate(M)),L(0))+(C*T0)**13*(U0-2)**12
            print('  u=2',U0==2,'gamma',gamma13==0,'bad',g19**13+gamma13!=0,flush=True)
            assert U0==2 or gamma13==0 or g19**13+gamma13!=0
            counts.append((h.degree(),gamma13==0))
    assert sorted(counts)==[(5,False),(5,True),(132,False)]

def edges():
    R=nmod_mpoly_ctx.get(tuple('cfvu'),13)
    c,f,v,u=R.gens();O=0*c;I=O+1
    F,*_=tests(-3*I,O,f,v,I,u)
    assert F[9]==0 and F[17]==3*v*(f-3)
    assert F[18].subs({'f':3})==8*v**2
    F,*_=tests(O,c,f,v,O,u)
    assert F[17]==11*c*v**2
    assert F[18].subs({'c':0})==8*f**3
    assert F[21].subs({'c':0,'f':0})==8*v**3
    F,*_=tests(I,c,f,-c*(I+7*c*c+f),O,u)
    assert F[9]==0 and not F[17]%c and not F[21]%c
    X,Y,Z=F[17]//c,F[18],F[21]//c
    m=X.resultant(Y,1).gcd(Z.resultant(Y,1))
    while not m%c:m=m//c
    assert m==(c*c-1)*(c*c+2)
    for a in (1,11):
        r=c*c-a
        z=(X%r).gcd(Y%r).gcd(Z%r)
        assert z==(f+6 if a==1 else f)
    assert not (-c*(I+7*c*c))%(c*c+2)
    for j in (1,-1):
        v=-2*I*j
        G,*_=tests(I,I*j,-6*I,v,O,u)
        assert G[25]==10*u+3*j and G[19]==10*u+11*j
        A=[I,O,I,I*j,I/4,I*j/2,I/4-6,v]
        assert (G[19]**13+sum(a**13*u**(19-i)for i,a in enumerate(A)))%G[25]==4*j*I
    print('h=1,c=0 and h=0 passed')

if __name__=='__main__':
    edges()
    run()
