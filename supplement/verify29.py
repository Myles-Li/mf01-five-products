"""Local and boundary certificates for all seven 29-sum cases.
Run via python -B verify29.py. --global also invokes the modular C++ rank tool.
"""
from flint import fmpq_poly,fmpq,ctx
from local29 import chart,local
from layer_audit import coefficients,analytic,write
from pathlib import Path
import subprocess,sys,re

if not __debug__:raise RuntimeError("Keep assertions enabled")
ctx.threads=1
# a: local weight limit, expected codimension bound
cases={8:(22,262),10:(16,249),12:(18,206),14:(15,268),
       16:(14,164),18:(17,275),20:(10,132)}

def infinity():
    z=fmpq_poly([0,1])
    K=coefficients({1:1,2:z},2,9)[9]
    W=coefficients({2:1,4:z},2,18)[18]
    assert K==W and K.degree()==4 and K.gcd(K.derivative()).degree()==0
    assert K(0)!=0 and K(fmpq(1,4))==0
    assert coefficients({1:z,2:1},2,9)[9][1]!=0
    assert 4*15 + 7 + 3 + 1 == 71

def finite(a,D,forms):
    b=29-a
    q=chart(a,forms)
    # Verify the special chart by polynomial differentiation, including all coefficients.
    R=forms[9].context()
    r,s,t,d=R.gens()
    A=a+2 if a%4==2 else a
    B=32-A
    from math import comb
    from collections import defaultdict
    def basis(i,j):return {i+k:(-1)**(j-k)*comb(j,k) for k in range(j+1)}
    shift=[(A,B,R.constant(1))]
    if a%4==2:shift.extend([(A-1,B,r),(A-2,B,s),(A,B-1,t)])
    else:shift.extend([(A,B-1,r),(A,B-2,s),(A,B-3,t)])
    check=defaultdict(int)
    for i,j,c in shift:
        for k,val in basis(i,j).items():check[k-1]+=k*val*c
    for i,v in enumerate([R.constant(1)]+q):
        for k,val in basis(a-1,b-1).items():
            check[k+4-i]-=32*val*(v-(d if i==4 else 0))
    assert not any(check.values())
    # Local quotient.
    w=(1,2,1,1+min(A//2,B//2)) if a%4==2 else (1,2,3,1+B//2)
    assert 4*w[-1]>D
    fs=[h.compose(*q) for h in forms.values()]
    count,dim,L=local(fs,D,w,0)
    # Ordinary roots. Direct calculation of the special-root multiplicity.
    z=fmpq_poly([0,1])
    Y=coefficients({1:-z},2,9)
    Z=coefficients({1:fmpq_poly([-1])},4,9)
    # Repeated multiplication: (1-s)^((b+1)/4).
    U=[fmpq_poly([1])]+[fmpq_poly([]) for _ in range(9)]
    for _ in range(b+1):
        U=[sum(Z[i]*U[k-i] for i in range(k+1)) for k in range(10)]
    F=sum(U[j]*Y[9-j] for j in range(10))
    assert F.degree()==9
    c0=0 if a%4==2 else 1
    while F(c0)==0:F=F//(z-c0)
    assert F.gcd(F.derivative()).degree()==0 and F(0)*F(1)!=0
    n=F.degree()
    m=(b+1)//2+1
    assert n==(B//4 if c0==0 else a//4)
    # Homogeneous costs of the interpolating polynomials, before padding by Z.
    assert (2*D if c0==0 else D)<=36
    cost=max(2*j+max(0,D+1-(1 if c0==0 else 2)*j)+n-1 for j in range(m))
    assert cost<=36
    print(a,b,w,D,"rows",count,"columns",dim,"rank",dim-L,
          "special",L,"ordinary",n,m,"sum",L+n*m+71,flush=True)
    return L+n*m+71

if __name__=="__main__":
    infinity()
    use_exe='--global' in sys.argv
    for a,(D,expected) in cases.items():
        f=analytic(a)
        lower=finite(a,D,f)
        assert lower==expected,(a,lower,expected)
        if use_exe:
            folder=Path(__file__).resolve().parent/'tmp'
            path=folder/f"audit{a}.txt"
            write(f,239,path)
            proc=subprocess.run([str(folder/'rank_shift.exe'),str(path),'51'],
                                capture_output=True,check=True,text=True)
            print(proc.stdout.splitlines()[-1],flush=True)
            result=re.search(r'columns 17605 rank at least (\d+) codimension at most (\d+)',proc.stdout)
            assert result and int(result[1])==17605-expected and int(result[2])==expected
    print("PASS local and boundary checks" + (" and global ranks" if use_exe else " (global ranks separate)"))
