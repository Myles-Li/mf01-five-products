r"""Check the exceptional L4 layers directly from centered polynomial input.

From MF-01: $env:PYTHONPATH=(Resolve-Path .\tmp\deps).Path
python -B agent_five/l4_patch.py
"""
from math import comb
from triple169 import Ctx, Mat, Poly, P, x, primary, col, full, cubic, weight, basis, forms


def rows():
    return [col(f) for f in (P(1,9)+P(-1,9), P(1,10)-P(-1,10),
                             x**25, x**23)]


def dual(part):
    assert Mat(part,13).rank()==4
    return [int(Mat(part+[[int(j==i) for j in range(5)]],13).det()) for i in range(5)]


def precision():
    t,a,b,c,d,u=Ctx.get(('t','a','b','c','d','u'),13).gens()
    N=full(cubic(t*t*a,t**3*b,t*t*c,t**3*d))
    # (x^26+u)N, with an arbitrary multiplier of the low sextic.
    for i in range(6):
        N[26+i]+=u*N[i]
    _,L,_,e,Q=forms(N)
    def root(poly,n):
        out=[poly[0]]
        for i in range(1,n+1):
            out.append((poly[i]-sum(out[j]*out[i-j] for j in range(1,i)))/2)
        return out
    B=root(root(N,16),8)
    diffs=(e[0]+u+1,e[1],e[2]-e[0]*N[3],4*B[3]-N[3],4*B[5]-N[5]+N[3])
    assert all(not weight(t,f,j) for f in diffs for j in range(4))
    assert all(not weight(t,B[2]+4,j) for j in range(2))
    # Remove the L_3 terms, zero for a legal candidate.
    r,s,h,k=L
    assert Q==[2*r*h+s*s-r*r*B[2],2*r*k+2*s*h-r*r*B[3],2*h*k-r*r*B[5]]
    print("Arbitrary low multiplier and exact Q coefficients OK")


def slope27():
    t,a,b,c,d=Ctx.get(('t','a','b','c','d'),13).gens()
    raw=full(cubic(t*t*a,t**3*b,t*t*c,t**3*d))
    raw[8]=9*t**9
    odd=primary(raw,True)
    cols=rows()
    assert cols==[[8,9,12,8,2],[6,0,4,11,7],[1,5,2,9,4],[8,2,8,9,2]]
    assert all(not weight(t,f,j) for f in odd for j in range(9))
    u9=10*(b*(a**3-3*b*b)-d*(c**3-3*d*d))
    u10=8*(a*a*(a**3-3*b*b)-c*c*(c**3-3*d*d))
    assert [weight(t,f,9) for f in odd]==[v*u9 for v in cols[0]]
    assert [weight(t,f,10) for f in odd]==[v*u10 for v in cols[1]]
    C=[weight(t,f,11) for f in odd]
    assert all(not p.subs({'a':0,'c':0}) for p in C)
    s=Poly([0,1],169)
    lift=[int(p[2])for p in primary(full(cubic(s*s,0*s,0*s,0*s)),True)]
    assert lift==[143,78,0,91,104]
    for r in (3,9):
        sub={'a':0,'b':1,'c':0,'d':r}
        tmp=[(r*p.derivative(1)+p.derivative(3)).subs(sub)*pow(r-1,-1,13) for p in C]
        y=[int(v.to_dict().get((0,)*5,0)) for v in tmp]
        assert tmp==[j*t**0 for j in y]
        v=[(j+12*(k//13))%13 for j,k in zip(y,lift)]
        assert y==[9,3,10,5,1] and v==[11,10,10,11,6]
        assert int(Mat(cols+[v],13).det())==7
        # Same coefficient extracted via t=s^4, A-=s, A+=r*s, B+=1, B-=r.
        N=full(cubic(r*s**9,s**12,s**9,r*s**12))
        N[8]=9*s**36
        direct=primary(N,True)
        assert [(int(f[45])+12*(int(f[9])//13))*pow(r-1,-1,13)%13
                for f in direct]==[(j+8*(r**5-1)*pow(r-1,-1,13)*k)%13
                                  for j,k in zip(v,cols[1])]
        print("27, lambda",r,"weight 11 slope",v,"det 7")
    assert (12+4*9)%13==9 and (9*12+9)%13==0 and (3*9-12)%13
    assert (1+4*4)%13 and (1+4*6)%13

def local169():
    direct,base=basis()
    inv=Mat([r[:4]for r in base],13).inv()
    def encode(v):
        m=list(map(int,(Mat([v[:4]],13)*inv).entries()))
        return m+[(v[4]-sum(a*r[4]for a,r in zip(m,base)))%13]
    # For the infinity columns use the opposite sign of L1.
    C={k:encode(v) for k,v in direct.items()}
    det=[int(Mat([[q[0]-11*q[1]]+q[2:4]+[-q[4]] for q in [C[c] for c in group]],13).det())
          for group in ('XVHJ','XVWT','XVWU')]
    assert det==[6,1,5]
    D=Poly([0,1],13)
    a,b,_,_,l=[sum(Poly([k],13)*D**(12-j) for j,k in enumerate(vec))
               for vec in zip(*[encode(col(comb(12,j)*x*(x*x-1)**j)) for j in range(13)])]
    assert a==3*D**9+9*D**7+10*D**6+5*D**5
    assert b==6*D**9+11*D**7+4*D**6
    assert l==4*D**7*(D+1)*(D+2)
    assert l.gcd(b)==D**6*(D+1)
    assert l.gcd(D*a-(9*D+2)*b)==D**6 and int(l(3))==6
    assert 40%13==1 and (180-2)%13==9
    print("169 close, determinants",det,"finite gcd",l.gcd(D*a-(9*D+2)*b))


def finite169():
    def appendK(Z):
        # (x^2 + 2)^13 N, i.e. D=3. Ignore the constant term.
        Q=[0*Z[0]]*32
        for i in range(14):
            for j,n in enumerate(Z):
                if 2*i+j<32:
                    Q[2*i+j]+=comb(13,i)*2**i*n
        return Q
    z,v,a,b=Ctx.get(('z','v','a','b'),13).gens()
    cols=rows()[:2]+[col(x*(x*x+2)**12),col(x**13)]
    assert cols[2:]==[[9,1,3,4,9],[0,12,0,0,0]]
    w=dual(cols)
    assert w==[9,0,4,10,4]
    general=primary(appendK(cubic(z,a*z*z,v*z,b*z*z)),True)
    assert all(not weight(z,f,j) for f in general for j in range(5))
    assert [weight(z,f,5) for f in general]==[
        10*(a-v**3*b)*m+8*(1-v**5)*n for m,n in zip(*cols[:2])]
    F=[weight(z,f,6).compose(z,v,6*z**0,6*v*v) for f in general]
    root=v**4+v**3+v*v+v+1
    # Keep the pure 13*z lift.
    s=Poly([0,1],169)
    lift=[int(f[1]) for f in primary(appendK(cubic(s,0*s,0*s,0*s)),True)]
    assert lift==[91,117,13,26,130]
    delta=pow(3,-10,13)
    assert delta==9 and 3*(1+10*6)%13==1
    R=[(f+delta*(k//13)*(1-v))%root for f,k in zip(F,lift)]
    assert R==[j*(v-1) for j in (1,2,8,4,8)]
    assert sum(j*f for j,f in zip(w,R))==9*(v-1)
    assert (v-1).gcd(root)==v**0
    print("169 finite D=3, dual",w,"residual",R,"det 9(v-1)")


if __name__=="__main__":
    precision()
    slope27()
    local169()
    finite169()
