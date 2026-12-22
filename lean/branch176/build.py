"""Reconstruct six polynomial multipliers and emit Lean witnesses.
Run from this directory. No Python computation is an axiom of the Lean proofs.
"""
import sys, os
from pathlib import Path
from math import prod
base=Path(os.getenv('MF01_BASE','../../supplement')).resolve()
sys.path.insert(0,str(base))
from verify_fixed_t176 import R,t,z,L,d,g,O,I,mul,sqrt,comb,raw,clear,ztarget
if not __debug__: raise RuntimeError("Assertions required")
work=Path('work')
work.mkdir(exist_ok=True)

def convert(T):
    # Recover membership in the original ideal without a case split on t.
    r,f,fs=raw(T)
    rho=r.subs({'t':0})
    u=g+(r-rho)//t
    co=[{} for _ in range(36)]
    for s in (base/'cert_t176'/f'fix176_{T}.cert').read_text().splitlines():
        k,n,j,A,b,D,H,v=map(int,s.split())
        assert k==b==0 and 0<=j<36 and 0<v<13 and min(A,D,H)>=0
        key=0,A,H,D,0
        assert key not in co[j]
        co[j][key]=v
    basis=[t**j for j in range(7)]+[u,u*u]
    M=[sum(R.from_dict(a)*b for a,b in zip(co[i:i+9],basis)) for i in range(0,36,9)]
    goal=g*g*z**ztarget[T]*((z+1)**2 if T==7 else I)
    diff=goal-sum(a*b for a,b in zip(M,fs))
    m=diff.degrees()[-1]
    w,rem=divmod(clear(diff,r,m),clear(f,r,3))
    assert not rem
    B=O
    for i in range(m-3,0,-1):
        c,rem=divmod(w.subs({'t':0}),(-rho)**i)
        assert not rem
        B+=c*g**i
        w,rem=divmod(w-c*(-r)**i,t)
        assert not rem
    B+=w
    A,rem=divmod(diff-B*f,t*g+r)
    assert not rem
    # The new variables t,L now stand for the original c,e.
    a=1+2*z
    b=T+3*z*z
    Y=[comb(16,i)*(-z)**i for i in range(17)]
    P=mul(Y,[I,a,b,t,d,L],32)
    P[6]+=g
    P[19]-=2*g*z**13
    S=sqrt(P,16)
    U=sqrt(S,8)
    G=[x-y for x,y in zip(mul(S,S,25),P)]
    ts=t+(5*z*a*a+11*z*b+10*a**3+3*a*b)/2
    ls=2*S[5]+z*S[4]+2*z*z*a**3+5*z*z*a*b+3*z*z*t+9*z**3*a*a+3*z**3*b+10*z**4*a+3*z**5
    J=mul(U,U,9)[9]-S[9]
    Q=[]
    for i in range(4):
        Q.append(G[20+i]-sum((Q[j]*U[i-j] for j in range(i)),O))
    E=[G[i+20]-f for i,f in enumerate(mul(U,Q,5))]
    six=[J,G[18],G[17],G[19],Q[1]-U[1]*Q[0]/2,E[5]-U[1]*E[4]]
    M=[x.compose(ts,z,ls,d,g) for x in [A/2,B]+M]
    assert sum(a*b for a,b in zip(M,six))==goal
    assert sum((a+I if i==0 else a)*b for i,(a,b) in enumerate(zip(M,six)))!=goal
    return S[1:]+U[1:]+Q+six+M

def pack(path,x):
    w=tuple(x.degrees()[i] for i in (1,0,3,2,4)) if x else (0,)*5
    z0,c0,d0,e0,g0=w
    assert z0<76 and c0<15 and d0<19 and e0<10
    codes=sorted(16*(z+76*(c+15*(d+19*(e+10*g))))+int(n)
                 for (c,z,e,d,g),n in x.to_dict().items())
    path=path.with_suffix('.spr')
    path.write_bytes(b''.join(int(v).to_bytes(4,'little') for v in codes))
    return 'data ⟨'+','.join(map(str,w))+'⟩ (sparse% "'+path.as_posix()+'")'

def emit(T):
    xs=convert(T)
    print('T',T,'direct identity OK, corrupted multiplier rejected, terms',sum(map(len,xs[-6:])),flush=True)
    data=[pack(work/f'n{T}_{i}.bin',x) for i,x in enumerate(xs)]
    name='Case'+str(T)
    s=f"""import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cert{T} : Table := ⟨
  """+',\n  '.join(data)+f"""⟩
theorem checked{T} : Audit {T} {ztarget[T]} cert{T} := by
  constructor <;> decide +kernel
#print axioms checked{T}
end MF01.Fibre
"""
    Path(name+'.lean').write_text(s,encoding='utf8',newline='\n')
if __name__=='__main__':
    for T in map(int,sys.argv[1:] or ztarget): emit(T)
