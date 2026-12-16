"""Low-weight linear module for the ordinary last gate of (12,14).
The shift vector corresponds to n,y*n,z with n=(1,R1,R3,R4,R7),
y=L4/(4*w), z=w/gamma. No nonconstant division in the input.
"""
from wmodule168 import *
from recurrence168 import recover
SHIFT=(3,4,6,7,10,7,8,10,11,14,0)
def build(special=True,plucker=False):
    R,W0,H,G,j,F,M,coef=columns(True)
    _,F,j,e,half_q,A,B0,C=raw()
    if special:
        zero=O;one=I
        gamma=-F[3].compose(O,O,c,d,f,h,v,u,O)
        def at(x):return x.compose(O,O,c,d,f,h,v,u,gamma)
        deg0=wt6
    else:
        zero=0*R.gens()[0];one=zero+1
        gamma=-F[3].subs({"g":0})
        def at(x):return x.compose(*R.gens()[:8],gamma)
        deg0=deg
    MM=[tuple(map(at,row))for row in M]
    high=list(map(at,F[:3]+F[4:]))
    high.extend(det([MM[i]for i in k])for k in indices[6:])
    W=list(map(at,W0));H=list(map(at,H));G=list(map(at,G))
    B=root(H,8);beta=B[1]/2
    J=list(map(at,j));E=list(map(at,e));q=[2*at(x)for x in half_q]
    ell=G[20]
    def L(p,s,r):
        V=[p,beta*p,s-(B[2]+B[1]*beta)*p]
        V.append(r-conv(B,V,3));return V
    actual=L(ell,G[22],G[23])
    X,Y=actual[2:]
    eta=B[5]-beta*B[4]
    Q3=conv(actual,actual,5)-beta*conv(actual,actual,4)-eta*ell*ell
    assert [conv(actual,actual,i)-ell*ell*B[i]for i in (2,3)]==[ell*x for x in q]
    def affine(p,s,r,t):
        line=L(p,s,r)
        Y0=[zero]+prod(B,line,3)
        def coeff(i):
            return 2*(3-i)*H[i]+sum(((7+2*i-3*k)*Y0[k]*H[i-k]for k in range(1,min(i+1,len(Y0)))),zero)
        m=-coeff(5)/2
        C=[coeff(i)for i in range(5)]
        _,psi,A,V,_=recover(W,H,C,line,m,True)
        en=[a+t*b for a,b in zip(A,V)]
        x,y=line[2:]
        qn=[2*x+(beta*beta-B[2])*p, 2*y+2*beta*x-B[3]*p]
        rho=[x*(2*Y-beta*X)-p*(2*beta**2*Y+ell*eta),
             y*(2*X-2*beta**2*ell)-beta*X*x-p*ell*eta]
        return [psi-W[7]*t]+en+qn+rho
    test=[affine(*[one if i==j else zero for i in range(4)])for j in range(-1,4)]
    psi,*vec=[tuple([a]+[b-a for b in row])for a,*row in zip(*test)]
    en=vec[:3];qn=vec[3:5];rho=vec[5:]
    den=[gamma,G[20],G[22],G[23],G[26]]
    for a,b in zip(qn+rho,q+[Q3,Q3]):
        assert sum((p*k for p,k in zip(a,den)),zero)==b
    def mul(row,k):return tuple(p*k for p in row)
    def sub(A,B):return tuple(a-b for a,b in zip(A,B))
    def cross(j,q):return sub(mul(q[1],j[0]),mul(q[0],j[1]))
    P=(zero,one,zero,zero,zero);empty=(zero,)*5
    N=[row+(zero,)for row in MM[:14]]+[psi,(G[26],zero,zero,zero,-gamma)]
    if plucker:
        for i,j in combinations(range(1,5),2):
            r=[zero]*5
            r[i]=den[j];r[j]=-den[i]
            N.append(tuple(r))
    out=[]
    def add(a=empty,b=empty,d=zero):out.append(a+b+(d,))
    for row in N:add(row)
    for row in N:add(b=row)
    for i in range(2):add(mul(en[i],-1),qn[i],J[i])
    for r in rho:add(mul(en[2],-ell),r,ell*J[2])
    D=J[0]*q[1]-J[1]*q[0]
    U=J[0]*E[1]-J[1]*E[0]
    Yn=sub(mul(en[0],q[1]),mul(en[1],q[0]))
    add(mul(Yn,-1),d=D)
    add(mul(cross(E,qn),-1),d=D)
    add(mul(P,-D),d=4*U)
    add(mul(P,-D),mul(Yn,4))
    add(mul(cross(J,en),-1),cross(J,qn))
    for i in range(2):
        X3=J[i]*E[2]-J[2]*E[i]
        for r in rho:add(sub(mul(P,J[2]*q[i]),mul(r,J[i])),d=4*X3)
    assert len(out)==(57 if plucker else 45)
    for row in out:
        weights=[deg0(x)+k for x,k in zip(row,SHIFT)if x]
        assert not weights or (len(set(weights))==1 and weights[0]<=40)
    return high,SHIFT,out
def run(full=False):
    if full:
        high,sh,rows=build(False,True)
        print("counts",len(high),len(rows),sum(map(len,high)),sum(len(x)for r in rows for x in r))
        hs,ss,rs=build(True,True)
        def top(p):return p.compose(O,O,c,d,f,h,v,u,O)
        assert hs==list(map(top,high)) and ss==sh
        assert [tuple(map(top,r))for r in rows]==rs
        print("specialization check passed")
        return
    S,sh,rows=build(True,True)
    T=Cone(S,72)
    V=T.module(sh,rows)
    report("nZY57",V)
    budget("nZY57",V,(50,60,65,70,72))
if __name__=="__main__":run("--full"in sys.argv)

