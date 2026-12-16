"""(12,14), two triple roots at infinity in residue characteristic 13.
Build each endpoint column by exact Hermite division, separately from the
derivative recurrence in agent_cross/inf168.py.
"""
from triple169 import (
    Ctx, Mat, Poly, forms, full, cubic, primary, weight, basis, nonintegral,
    split_cube, distinct_at_nine, weight12,
)
from math import comb
from flint import fmpq_poly, nmod_poly, ctx
ctx.threads=1
if not __debug__:
    raise RuntimeError("enable assertions")

def endpoints():
    # h=1, k=s. Descending coefficient lists. Recover general h,k by homogeneity.
    s=fmpq_poly([0,1])
    I=s**0;O=0*s
    def conv(A,B,n):
        return sum((A[j]*B[n-j] for j in range(max(0,n+1-len(B)),min(n+1,len(A)))),O)
    def T(p,q):
        A=[I*comb(p,i)*(-1)**i for i in range(p+1)]
        B=[comb(q,i)*(-s)**i for i in range(q+1)]
        return [conv(A,B,i) for i in range(p+q+1)]
    A=T(13,11)
    E=[25*a/(25-i) for i,a in enumerate(A)]
    T0=T(14,12)
    def red(p):
        assert all(int(a.q)%13 for a in p)
        return nmod_poly([int(a.p)*pow(int(a.q),-1,13) for a in p],13)
    for p in E:red(p)
    for i in range(7):
        Q=[I]
        for n in range(1,7-i):Q.append(-conv(T0,Q,n))
        R=[O]*i+[conv(T0,Q,n) for n in range(32-i)]
        lead=R[7]
        for j in range(7,32):R[j]-=lead*E[j-7]
        assert R[:8]==[I*int(j==i) for j in range(8)]
        for at,n in [(I,14),(s,12)]:
            for j in range(1,n):
                assert not sum(comb(32-k,j)*R[k]*at**(32-k-j)for k in range(33-j))
        for j in range(8,32):
            d=R[j]+(1+s**13)*int(j==13+i)-(s**13-1)*int(j==19)-s**13*int(j==26+i)
            a=red(d/13)
            assert d.degree()<=j-i
            if j in (9,11,13,15,17):
                n=(j-9)//2
                if i==6:
                    z=[10,12,11,9,3][n]
                    assert a==nmod_poly([0]*(j-i)+[z],13)
                    assert int(red((d-13*z*s**(j-6))/169)[0])==[6,11,8,5,7][n]
                if i==4:
                    assert int(a[0])==[1,6,12,10,6][n]
    print("Endpoint expansion from two-end Hermite division PASS")

def close():
    R=Ctx.get(('z','i','k'),13)
    z,i,k=R.gens()
    c=11
    N=cubic(c*z,z*(1+i),c*z,z)
    Z=full(N)
    H=5*z**3*i
    Z[7]+=5*H
    Z[9]+=12*H
    Z[11]+=11*H
    Z[13]+=9*k*z*H
    for j in (0,2,4,6):Z[13+j]+=N[j].subs({'i':0})*H
    Z[19]+=(N[6].subs({'i':0})+3*k*z)*H
    def lin(p,j):
        return weight(z,p.derivative(1).subs({'i':0}),j)
    def omega(p):
        F,L,J,E,Q=forms(p)
        return 5*F[17]+2*F[19]+2*F[21]+9*F[25]+L[3]-L[0]*p[3]/8
    assert not any(lin(f,3)for f in primary(Z,True))
    assert lin(omega(full(N)),4)==7+0*k
    assert lin(omega(Z),4)==7*k+4
    s=Poly([0,1],169)
    P=full([s**0,s*0,-3*s**0,s,3*s**0,3*s,-s**0])
    assert int(omega(P)[1])==91
    assert (4+9*7)%13==2
    assert -5*pow(11,-1,13)%13==9
    assert -10*pow(9,-1,13)%13==9
    assert 9*9%13==3 and (-2*pow(7,-1,13))**3%13==1
    print("Equal leading roots: 7*k+2 vs k^3=3 PASS")

def separated(direct,base):
    R=Ctx.get(('z','a','c','b'),13)
    z,a,c,b=R.gens()
    N=cubic(a*z,z,c*z,b*z)
    F,L,J,E,Q=forms(full(N))
    assert weight(z,N[5]-3*N[3],1)==-8*(a-c)
    assert not weight(z,F[9],1) and weight(z,F[9],2)==6*(a-b*c+1-b*b)
    for i,expected in zip((17,18,19,21,25),
           (6*b**3+7,7*b**3+7,10*b**3+3,9*b**3+4,6*b**3+7)):
        assert not any(weight(z,F[i],j)for j in range(3))
        assert weight(z,F[i],3)==expected
    assert weight(z,L[3],3)==8*b**3+5
    s=Poly([0,1],169)
    row=forms(full(cubic(0*s,0*s,0*s,0*s)))
    assert int(row[0][18][0])==130
    M=Mat([base[0]]+[direct[k][:5]for k in "XVHJ"],13)
    assert int(M.det())==8
    for inputs,out in [
        ([3,0,11,7,4],[0,5,1,8,5]),
        ([12,0,5,2,3],[0,7,4,6,7])]:
        assert list(map(int,(-Mat([inputs],13)*M.inv()).entries()))==out
    print("Distinct leading roots: cubic terms and both projected kernels PASS")

if __name__=="__main__":
    endpoints()
    direct,base=basis()
    nonintegral()
    split_cube()
    distinct_at_nine()
    weight12(direct,base)
    close()
    separated(direct,base)

