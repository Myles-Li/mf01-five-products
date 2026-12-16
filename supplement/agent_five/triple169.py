"""MF-01, 169: double triple at infinity. No degree 14 endpoint condition.
Run from MF-01 with tmp/deps on PYTHONPATH. Only local data are read.
All matrices over F_13, one independent lifted Taylor coefficient mod 169.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flint import nmod_poly as Poly, nmod_mat as Mat, nmod_mpoly_ctx as Ctx, ctx
from lastgate import forms
from agent_gate.infinite169 import tail, red
from verify_triple13 import P, x, M
ctx.threads = 1
if not __debug__:
    raise RuntimeError("Assertions required")


def full(N):
    return N + [0*N[0]]*(32-len(N))


def cubic(alpha,beta,gamma,eps):
    one=alpha**0
    h=[one,-3*one,3+alpha,-1-alpha+beta]
    k=[one,3*one,3+gamma,1+gamma-eps]
    return [sum(h[j]*k[m-j] for j in range(max(0,m-3),min(3,m)+1)) for m in range(7)]


def primary(Z,check=False):
    F,L,J,E,Q=forms(Z)
    out=[F[17],F[19],F[21],F[25],L[3]]
    if check:
        # Independent recovery of the five entries via two square roots,
        # and descending long division by the second root, for centered input.
        def square(X,n):
            vals=[]
            for k in range(n+1):
                v=0*X[0]
                for b in range(max(0,k+1-len(X)),min(k+1,len(X))):
                    v+=X[b]*X[k-b]
                vals.append(v)
            return vals
        def root(X,n):
            r=[X[0]]
            for k in range(1,n+1):
                r.append((X[k]-square(r,k)[k])/2)
            return r
        S=root(Z,16)
        B=root(S,8)
        R=[a-b for a,b in zip(square(S,31),Z)]
        assert not B[1]
        answer=R[17:20:2]
        ls=[]
        for k in range(20,25):
            w=R[k]
            ls.append(w)
            for j in range(8):
                R[k+j]-=w*B[j]
        assert out==answer+[ls[1],R[25],ls[3]]
    return out


def col(u,extra=False):
    z=Poly([0,1],13)
    Z=[int((M*x**26)[32-j,])+z*int(u[32-j,]) for j in range(32)]
    f=primary(Z,True)
    if extra:
        F,L,j,e,q=forms(Z)
        f.append(j[2]+2*j[1]-10*F[9])
    return [int(r[1]) for r in f]


def basis():
    raw={'X':x**25,'V':x**23,'W':x**21,'U':x**19,
         'H':x**13*M,'J':x**13,'T':x**13*(M-1)}
    mm=[P(1,9)+P(-1,9),P(1,10)-P(-1,10)]
    direct={k:col(v,True) for k,v in raw.items()}
    base=list(map(col,mm))+[col(raw[k])for k in 'HJ']
    inv=Mat([r[:4] for r in base],13).inv()
    C={}
    for k,v in direct.items():
        b=list(map(int,(Mat([v[:4]],13)*inv).entries()))
        C[k]=b+[(sum(s*r[4] for s,r in zip(b,base))-v[4])%13]
    assert C=={'X':[1,8,8,8,2],'V':[7,1,1,3,6],'W':[3,0,7,5,2],
               'U':[2,6,5,2,1],'H':[0,0,1,0,0],'J':[0,0,0,1,0],
               'T':[0,0,1,12,0]}
    groups={'XVHJ':([9,6,0,1],12,2,2),'XVWT':([5,12,11,1],5,0,7),
            'XVWU':([11,10,2,1],11,9,6)}
    assert Mat([C[k][1:4] for k in 'XHJ'],13).det()
    for group,(v,a,b,q) in groups.items():
        cols=[C[k] for k in group]
        assert Mat([r[:4] for r in cols],13).det()
        assert Mat([r[1:4] for r in cols],13).rank()==3
        assert [sum(y*z for y,z in zip(v,r))%13 for r in zip(*cols)]==[a,0,0,0,b]
        assert Mat([[r[0]-9*r[1]]+r[2:] for r in cols],13).det()
        assert sum(s*direct[k][-1] for k,s in zip(group,v))%13==q
    assert all((-r[1]+2*r[2]+2*r[3]+r[4])%13==0 for r in [C[k]for k in 'XVWT'])
    coeff=[5,2,2,9,1]
    assert all(sum(y*z for y,z in zip(coeff,r))%13==0
               for r in [base[0]]+[direct[k]for k in 'XVWT'])
    print("Three four-column spaces, kernels, R correction and linear form OK")
    return direct,base


def weight(z,f,j):
    T=z.context()
    return T.from_dict({(0,)+m[1:]:v for m,v in f.to_dict().items() if m[0]==j})


def nonintegral():
    T=Ctx.get(('t','a','b','i','u'),13)
    t,a,b,i,u=T.gens()
    N=cubic(t*t*(a+i),t**3*(b+i*u),t*t*a,t**3*b)
    F,L,J,E,Q=forms(full(N))
    U=J[1]+J[0]*E[1]-10*F[9]
    R=J[2]+2*J[1]+J[0]*(2*E[1]+E[2])-10*F[9]
    V=R-4*a*t*t*F[9]-10*a*t*t*U
    def lead(f,d):
        return weight(t,f.derivative(3).subs({'i':0}),d)
    assert all(not weight(t,V,j)for j in range(7))
    assert not lead(V,7)
    assert lead(V,8)==10*b*(a*u+b)
    assert lead(V,9)==3*a**3*u+5*a*a*b+7*b*b*u
    assert lead(U,6)==9*a*a+12*b*u
    assert lead(F[9],5)==6*(a*u+b) and lead(F[9],6)==lead(U,6)
    assert (5-3-7*4)%13==0
    print("Infinite w, close branches: exact remainder to weight 9 OK")


def split_cube():
    T=Ctx.get(('t','a','b','c','d'),13)
    t,a,b,c,d=T.gens()
    N=cubic(t*t*a,t**4*b,t*t*c,t**4*d)
    F,L,J,E,Q=forms(full(N))
    R=J[2]+2*J[1]+J[0]*(2*E[1]+E[2])-10*F[9]
    assert all(not weight(t,R,j)for j in range(8))
    for r,val in [(3,3),(9,12)]:
        y=weight(t,R,8).subs({'a':1,'b':4,'c':r,'d':4*r*r%13})
        assert y==0*a+val
    print("Distinct cubic ratios: weight 8 residues 3,12 OK")


def distinct_at_nine():
    T=Ctx.get(('t','a','b','c','d'),13)
    t,a,b,c,d=T.gens()
    N=cubic(t*t*a,t**3*b,t*t*c,t**3*d)
    F,L,J,E,Q=forms(full(N))
    R=J[2]+2*J[1]+J[0]*(2*E[1]+E[2])-10*F[9]
    U=J[1]+J[0]*E[1]-10*F[9]
    a1=d*d+d+1
    a0=11*(d+1)
    b1=d*d+d
    b0=3*(d*d+d+1)
    c1=d**3+10*d*d+10*d+1
    c0=8*d*d+11*d+8
    def sub(p):return p.compose(t,c*d,a**0,c,d)
    assert weight(t,F[9],5)==6*(a*b-c*d)
    assert weight(t,F[9],6)==weight(t,U,6)
    assert all(not weight(t,R,j)for j in range(7))
    assert weight(t,R,7)==-(a+c)*(a*b-c*d)
    assert sub(weight(t,R,8))==c*(d-1)*(c**3*c1+c0)
    assert sub(weight(t,U,6))==3*(d-1)*(c**3*a1+a0)
    assert sub(weight(t,F[17],9))==2*(d-1)*(c**3*b1+b0)
    P=a1*b0-a0*b1
    S=a1*c0-a0*c1
    assert P==3*(d*d+3*d+4)*(d*d+4*d+10)
    assert S==10*(d*d+10*d+1)*(d-1)**2
    assert P.gcd(S)==d**0
    print("Distinct branches, 9 ell=1: two coprime determinants OK")

def weight12(direct,base):
    assert int(Mat([base[0]]+[direct[k][:5]for k in 'XVHJ'],13).det())==8
    for l in (3,9):
        z=Poly([0,1],169)
        c=12*(1+l)
        N=cubic(c*z,z,c*z,l*z)
        rr=primary(full(N),True)
        assert all(not int(f[j])%13 for f in rr for j in (1,2,3))
        r=[(int(f[1])//13*9+int(f[4])-(10*5*(1-l) if j==4 else 0))%13
           for j,f in enumerate(rr)]
        assert r=={3:[3,0,11,7,4],9:[12,0,5,2,3]}[l]
        def det(keys):
            return int(Mat([base[0]]+[direct[k][:5] for k in keys]+[r],13).det())
        d=[det(q)for q in ('XVJ','XVH','XHJ','XVT')]
        assert d=={3:[12,12,5,0],9:[9,9,7,0]}[l]
        assert Mat([base[0]]+[direct[k][:5] for k in 'XVT'],13).rank()==4
        print("lambda",l,"residual",r,"determinants",d)


def close_omega():
    tailQ,G=tail(True)
    assert red(G[4](1,1))==6
    T=Ctx.get(('z','i','k'),13)
    z,i,k=T.gens()
    c=11
    N=cubic(c*z,z*(1+i),c*z,z)
    Z=full(N)
    H=5*z**3*i
    Z[7]+=5*H
    Z[9]+=12*H
    Z[11]+=11*H
    Z[13]+=-6*k*z*H
    for j in (0,2,4,6):Z[13+j]+=N[j].subs({'i':0})*H
    Z[19]+=(N[6].subs({'i':0})+2*k*z)*H
    def lin(p,j):
        return weight(z,p.derivative(1).subs({'i':0}),j)
    def omega(p):
        F,L,J,E,Q=forms(p)
        return 5*F[17]+2*F[19]+2*F[21]+9*F[25]+L[3]-L[0]*p[3]/8
    assert not any(lin(f,3) for f in primary(Z,True))
    assert lin(omega(full(N)),4)==7+0*k
    assert lin(omega(Z),4)==3*k+4
    # Independent coefficient of z*i over Z/(13^2).
    s=Poly([0,1],169)
    Z2=full([s**0,0*s,-3*s**0,s,3*s**0,3*s,-s**0])
    assert int(omega(Z2)[1])==91
    assert (4+9*7)%13==2
    assert (-2*pow(3,-1,13))**3%13==5
    print("Exceptional cancellation: 3k+2 and k^3=9 incompatible")


if __name__=='__main__':
    direct,base=basis()
    nonintegral()
    split_cube()
    distinct_at_nine()
    weight12(direct,base)
    close_omega()

