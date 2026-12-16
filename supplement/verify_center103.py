"""The centred (12,14) case. Characteristic-103 support and mixed-characteristic checks."""
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,fmpq_mat,fmpq
from math import comb
from square28 import coeff,sparse_local
from special_bal14 import sparse_odd
from tail_lift import chart
from quartic12 import quartic
from lastgate import forms
from module13 import det
from centered_system import coeffs
from tangent_center import dims,obstruction,reduced
from center_charts import jets
from angular12 import angular
from small_angular import equations,local
from center_cert import build,audit
import sys
if not __debug__:raise RuntimeError('enable assertions')
p=103
def residue(c):
    return int(c.p)*pow(int(c.q),-1,p)%p if hasattr(c,'q')else int(c)%p
def mod(f):
    T=nmod_mpoly_ctx.get(f.context().names(),p)
    return T.from_dict({m:residue(c)for m,c in f.to_dict().items()})
def large():
    T=fmpq_mpoly_ctx.get(('p3','p4','p5','p6','p7'));x=T.gens();z=0*x[0]
    F=forms([z+1,z,z+20,*x]+[z]*24)[0]
    A=fmpq_mat([[F[k].derivative(i)(100,100,1000,2500,0)for i in range(5)]for k in (9,17,18,19)])
    B=fmpq_mat([row[:4]for row in A.tolist()])
    assert residue(B.det()) and (-B.inv()*fmpq_mat([[row[-1]]for row in A.tolist()]))[1,0]==fmpq(1,50)
    T=nmod_mpoly_ctx.get(('z','t'),p);z,t=T.gens()
    A=coeffs(12,14,25)
    P=[z*0+1]+[(26*A[j]*z+(25*t/2500-26*A[1]*z)*A[j-1])*z**(j-1)/(26-j)for j in range(1,17)]
    q=coeff(P[1:],2,16)
    assert z+t/5000==z+46*t
    assert q[14].gcd(q[15])==(z+29*t)*(z+46*t)
    assert q[14].gcd(q[15]).gcd(q[16])==z+46*t
    T=fmpq_mpoly_ctx.get(('x',));x,=T.gens()
    one=x*0+1
    b=sum(h*x**(8-i)for i,h in enumerate(coeff([one*0,one*10,one*50],2,8)))
    J=b**2-x**13*(x**3+10*x+50)
    L=x**4+5*x*x-25*x
    E=x**12+10*x**10-b*L
    def pi(h):
        f=h-h.to_dict().get((8,),0)*b
        return [f.to_dict().get((k,),0)for k in (6,5,3)]
    D=det(*(pi(h)for h in (J,E,L*L)))
    assert D==28808593750 and residue(D)==98
    print('large direction: determinant after normalization',D,'mod',p,residue(D),flush=True)
def numerical():
    k=3794;D=83+4*k
    N=lambda u:sum(u+1-2*i for i in range(u//2+1))
    overlap=2*N(48)-N(39)-N(43)-49
    assert overlap==275
    n=0
    for j in (1,2,3):
        for i in range(49-2*j,2*k+21):
            assert 2*j+i>48 and D-2*i-3*j+1>27 and D-2*i>41 and i-1>15
            n+=1
    assert n==22692==6*k-72
    m=0
    for i in range(24,k+17):
        assert 2+2*i>48 and D-4*i>15 and D-3-4*i>=0 and D-3-4*i+i>41
        m+=1
    assert m==3787==k-7
    total=sum([34319,11437,15256,211-28,394-41,21-8,1144-overlap,n,m,28])
    assert total==88937==1675+23*k
    T=fmpq_mpoly_ctx.get(('r','d'));r,z=T.gens()
    h=coeff([2*r,r*r+z],2,10)
    assert mod(h[9]//z).gcd(mod(h[10]//z))==1
    assert all(residue(fmpq(x,5)) for x in (52,32,37))
    print('counts:',total,'including ordinary-point coprimality',flush=True)
def angles():
    R=fmpq_mpoly_ctx.get(('z','a','v'));z,a,v=R.gens()
    for H,n,l0,k in ((angular(cache=False),3,-16,2),(equations(),5,-14,4)):
        h=[f.compose(z,0*z,a,v) for f in H]
        assert all(f.compose(z,0*z+1,0*z)%(z**3)==0 for f in h)
        # Degree 85 after specialization, all odd layers receive 1 at infinity.
        assert dims(h,(1,2,3),D=85,p=p)[-1]==n
        G=mod(h[0])*0
        for f in h:G=G.gcd(mod(f.compose(0*z,a,v)))
        assert G==mod(v)
        Fs=[f.compose(z,1+0*z,v)for f in h[:2]]
        A,B=[f.derivative(2).subs({'z':0,'v':0}).to_dict()[(0,0,0)]for f in Fs]
        assert residue(A) and residue((Fs[1]*A-Fs[0]*B).to_dict()[(3,0,0)])
        for f in Fs:
            assert all(m[2] or m[0]>=3 for m in f.monoms())
        for f in h:
            g=f.compose(1+0*z,l0+a,-2*a)
            # At the small square, H=T*((x+1)^2+delta), hence t=-2 delta.
            assert all(m[1]>=k for m in g.monoms()),(l0,k,g)
        print('axis and finite angular contribution',n,l0,k,flush=True)
    w,F,g=local(10)
    t=F[0].context().gens()[1]
    A,B,C,X,Y,Z,_,_=F[0].context().gens()[-8:]
    assert F[0]==A*t*(4*t*A*C-3*t*B**2-20*A*Z+10*B*X)/6400
def center():
    H,L,I=obstruction(reduced(12))
    a,b,e,c,v=H[0].context().gens()
    assert dims(H+L,D=33,p=p)[-1]==8
    assert dims(H+L+[a],D=35,p=p)[-1]==0
    assert residue(H[1](0,0,0,1,0))!=0
    T=nmod_mpoly_ctx.get(('e','v'),p);E,V=T.gens()
    for B in (0,1):
        K=[]
        for f in H+L:
            g=T.constant(0)
            for m,t in f.to_dict().items():
                if not m[0] and not m[3]:g+=residue(t)*B**m[1]*E**m[2]*V**m[4]
            if g:K.append(g)
        A=E*0
        for f in K[1:]:A=A.gcd(K[0].resultant(f,1))
        assert A==((E-1)*E**2*(E+1)**4 if B else E**24)
        if B:
            for r,h in ((0,V),(1,1),(-1,V-(V*0+1)/4)):
                A=E*0
                for f in K:A=A.gcd(f.subs({'e':r}))
                assert A==h
    assert mod(715-4004*b+6160*b*b-2240*b**3).gcd(mod((-4004+12320*b-6720*b*b)*(4*b-1)))==1
    print('finite-centre directions and cubic simple roots checked',flush=True)
    for j,d in ((0,3),(1,10),(2,4)):
        L,_=jets(j,d)
        A,B=L;s,r=A.context().gens()
        if j==0:
            assert A==7*s*r*r/512
        elif j==1:
            for f in L:assert not f%(s*r)
            def part(f,k):
                f=f//(s*r)
                assert min(m[0]+2*m[1] for m in f.monoms())==k
                return f.context().from_dict({m:c for m,c in f.to_dict().items() if m[0]+2*m[1]==k})
            u=part(A,6);v=part(B+21*A/4,8)
            assert mod(u).gcd(mod(v))==1
            print('cusp residual forms',u,v,flush=True)
        else:
            assert A==-145*s**3/216+7*s*r**3/4
            assert B==91*s**3/216-7*s*r**3/4
            assert mod(A//s).gcd(mod(B//s))==1
def boundary_counts():
    F,w=chart(12,True,27,True,True,0)
    assert sparse_local(F,27,w,p)[:4]==(196,406,195,211)
    F,w=chart(12,False,41,True,True,p)
    assert sparse_odd(F,41,w,(1,0,1),p)[:4]==(985,1260,866,394)
    assert len(quartic(15,p=p))==21
    print('the three boundary dimensions checked',flush=True)
if __name__=='__main__':
    from check_center_coords import coordinates
    coordinates();numerical();large();center();angles()
    if '--counts' in sys.argv or '--full' in sys.argv:boundary_counts()
    if '--build' in sys.argv or '--full' in sys.argv:build(48,p)
    if '--audit' in sys.argv or '--full' in sys.argv:
        s=audit(48,p)
        assert 'length 1144 at 48' in s and 'delta is zero' in s
    if '--global' in sys.argv:
        from verify_rect12 import sections,transfer
        sections(p);transfer(p)
