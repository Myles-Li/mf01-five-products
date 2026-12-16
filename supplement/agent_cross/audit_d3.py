"""Rebuild both D3 inputs, compare minors, and check the two retained columns."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_ordinary27_linear import prepare,conv,prod,degree,determinant,wt,write13
from audit_ordinary27_quad import inspect
from math import comb
if not __debug__:raise RuntimeError('enable assertions')

def moments(k):
    T,rows,h,C,W5,cols,F,L,J,E,q,P=prepare(k)
    z,a,b,c,d,e,g=T.gens()
    V=prod(C,prod(C,C,7),7)
    Z=[comb(k,i)*(-z)**i for i in range(k+1)]
    I=[0*z]+[V[i]/(i+1) for i in range(7)]
    A=prod(Z,W5,7)
    D=prod(I,A,7)
    D3=D[4]
    minor=determinant([r[2:]for i,r in enumerate(rows)if i!=3-k])
    assert minor==(2,11,11)[k-1]*z**(k*(k-1)//2)*D3
    assert degree(D3)==3
    unit=z**0
    for i in (1,3,4,5,7):
        dD=[unit if j==i else 0*z for j in range(8)]
        dD[2]=C[1]*dD[1]/2
        err=[sum((n-2*j-6)*V[n-j]*dD[j] for j in range(n+1)) for n in range(8)]
        U=[0*z]
        for n in range(1,8):U.append(err[n]-conv(Z,U,n))
        assert U[1]==6*dD[1] and U[2]==(P[1]+6*k*z)*dD[1]
        assert not conv(A,U,7) and not conv(D,U,7)
    return (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,A,D)

def check_pair(out):
    pairs=[list(map(int,line.split()[2:])) for line in out.splitlines() if line.startswith('pair 12 ')]
    assert pairs
    data=pairs[0]
    assert len(data)==70 and data[:14]==[12,0,0,0,0,0,0,11,1,0,0,0,0,0]
    u=list(zip(data[14::2],data[15::2]))
    assert u[:8]==[(1,0),(0,1),(11,12),(3,9),(0,9),(8,12),(5,3),(12,2)]
    # X^2=12+2X, equivalently (X-1)^2=0, so in any field X=1.
    values=[(a+b)%13 for a,b in u]
    assert values[7:]==[values[i]*values[j]%13 for i in range(1,7)for j in range(i,7)]
    assert values[1:7]==[1,10,12,9,7,8]
    L,j,t,q,_=inspect(2,values[1:7])
    det=sum(j[i]*(t[(i+1)%3]*q[(i+2)%3]-q[(i+1)%3]*t[(i+2)%3]) for i in range(3))%13
    assert det==10
    print('det(j,eta,q) =',det)

def check(k,run=False):
    (T,rows,h,C,W5,cols,F,L,J,E,q,P),(I,A,D)=moments(k)
    print('k =',k,'D3 =',D[4],flush=True)
    if k==1:return
    path=here/('d3k%d.txt'%k)
    data=path.read_bytes() if path.exists() else None
    write13(path,list(F.values())+[D[4]],wt)
    if data is not None:assert path.read_bytes()==data
    exe,log=('pair13','tmp/d3k2pairfinal.log') if k==2 else ('down13','agent_cross/d3k3.log')
    if run:
        out=subprocess.check_output([str(here.parent/'tmp'/(exe+'.exe')),str(path),
                                     '6','44','1','123456','7','eg:0605600'],text=True)
    else:out=(here.parent/log).read_text(encoding='utf-8-sig')
    if k==2:check_pair(out)
    if k==3:assert out.splitlines()[-1]=='variable 6 unit at weight 6'

if __name__=='__main__':
    for k in (1,2,3):check(k,'--rerun' in sys.argv)
    print('Symbolic D3 identities, input comparison and both exclusions checked.')
