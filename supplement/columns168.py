"""Downward differential recursion, free coefficients of A."""
from itertools import combinations
from flint import nmod_mpoly_ctx,ctx
from recurrence168 import recover,prod,conv,root,write13
ctx.threads=1
if not __debug__:raise RuntimeError("use assertions")
def columns(quartic=False):
    R=nmod_mpoly_ctx.get(tuple('abcdfhvug'),13)
    a,b,c,d,f,h,v,u,g=R.gens()
    z=0*a;one=z+1
    W=prod([one,a,b,c,d,f,h],[one,a,b,c,d,f,h],6)+[v]
    P=W+[z]*5+[-u*x for x in W]+[z]*12
    P[19]-=g
    H=root(P,16); B=root(H,8); beta=a/4
    G=[conv(H,H,i)-P[i] for i in range(33)]
    J=[conv(B,B,i)-H[i]for i in range(9,14)]
    j=[J[1],J[2],J[4]-beta*J[3]]
    high=[J[0],G[17],G[18],G[19]]
    high+=([G[21]-3*beta*G[20]] if quartic else [G[20],G[21]])
    def equations(p,s,r):
        L=[p,beta*p,s-(B[2]+B[1]*beta)*p]
        L.append(r-conv(B,L,3))
        Y=[z]+prod(B,L,3)
        def coeff(i):
            return 2*(3-i)*H[i]+sum(((7+2*i-3*k)*Y[k]*H[i-k]for k in range(1,min(i+1,len(Y)))),z)
        m=-coeff(5)/2
        ell=m-conv(B,L,4)
        Y=[z]+prod(B,L+[ell],5)
        assert not coeff(5)
        C=[coeff(i)for i in range(5)]
        eq,psi,A,V,Y=recover(W,H,C,L,m,True)
        out=[coeff(6),eq[7]]+[eq[i]for i in range(15,21)]
        out.extend(G[i+19]-g*Y[i]for i in ([1,3,4,5,6]if quartic else [3,4,5,6]))
        out.append(v*H[16]-g*C[4])
        out.append(v*G[26]-g*psi)
        if not quartic:out.append((v*A[0]+psi)*j[1]-(v*A[1]+2*a*psi)*j[0])
        return out,(A[1]-V[1]*A[0],A[2]-V[2]*A[0])
    E0,M0=equations(z,z,z)
    cols=[E0]
    projected=[M0]
    for i in range(0 if quartic else 1,3):
        E,M=equations(*[one if i==k else z for k in range(3)])
        cols.append([x-y for x,y in zip(E,E0)])
        projected.append([x-y for x,y in zip(M,M0)])
    return R,W,H,G,j,high,list(zip(*cols)),list(zip(*projected))
weights=(1,2,3,4,5,6,7,13,19)
def deg(f):return sum(x*y for x,y in zip(weights,f.monoms()[0])) if f else -1000
def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**i)*x*det([L[:i]+L[i+1:]for L in M[1:]])for i,x in enumerate(M[0])if x)
def inputs(quartic=False,cap=32,verbose=False,project=False):
    R,W,H,G,j,high,M,aa=columns(quartic)
    a,b,c,d,f,h,v,u,g=R.gens()
    if verbose:print([deg(r[0])for r in M])
    n=len(M[0]);offset=8 if quartic else 7
    for idx in combinations(range(len(M)),n):
        total=sum(deg(M[i][0])for i in idx)-offset
        if total>cap+19:continue
        if total>cap and (sum(i>=8 for i in idx)<2):continue
        Z=det([M[i]for i in idx])
        if not Z:continue
        for x in (g,v,u):
            while not Z%x:Z=Z//x
        if deg(Z)>cap:continue
        if verbose:print(idx,deg(Z),len(Z))
        high.append(Z)
    if not quartic and (cap>=41 or project):
        D=det([M[i][1:]for i in (0,1)])
        s=det([(row[2],row[0])for row in M[:2]])
        r=det([(row[0],row[1])for row in M[:2]])
        x,y=[L[0]*D+L[1]*s+L[2]*r for L in aa]
        h1=j[1]-2*a*j[0];h2=j[2]-(W[3]-a*W[2]/4)*j[0]
        high.append(4*x*x*h2-4*x*y*h1+s*(2*r-5*a*s/4)*h1*h1)
    return high
if __name__=='__main__':
    polys=inputs(False,32,True)
    print(len(polys),sum(map(len,polys)))
    write13('tmp/cc168.in',polys,weights)
