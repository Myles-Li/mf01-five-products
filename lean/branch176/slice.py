"""Handle the non-normalizable case at distance one, a=2 and b arbitrary.
The first packed variable, named z in a Pt, now denotes b.
"""
from build import *
def forms():
    a=I*2
    b=z
    Y=[I*comb(16,i)*(-1)**i for i in range(17)]
    c=t-(5*a*a+11*b+10*a**3+3*a*b)/2
    S0=sqrt(mul(Y,[I,a,b,c,d,O],5),5)
    e=L-2*S0[5]-S0[4]-2*a**3-5*a*b-3*c-9*a*a-3*b-10*a-3
    P=mul(Y,[I,a,b,c,d,e],32)
    P[6]+=g
    P[19]-=2*g
    S=sqrt(P,16);B=sqrt(S,8)
    G=[u-v for u,v in zip(mul(S,S,25),P)]
    J=mul(B,B,9)[9]-S[9]
    r=J.subs({'g':0})/2
    assert J==2*(t*g+r)
    Q=[]
    for i in range(4):Q.append(G[20+i]-sum((Q[j]*B[i-j]for j in range(i)),O))
    E=[G[i+20]-x for i,x in enumerate(mul(B,Q,5))]
    six=[J,G[18],G[17],G[19],Q[1]-B[1]*Q[0]/2,E[5]-B[1]*E[4]]
    rho=r.subs({'t':0})
    u=g+(r-rho)//t
    co=[{} for _ in range(36)]
    for s in (base/'agent_cross/q4/slice2_-1.cert').read_text().splitlines():
        k,n,j,A,bv,D,H,v=map(int,s.split())
        assert k==A==0 and 0<=j<36 and 0<v<13 and min(bv,D,H)>=0
        key=0,bv,H,D,0
        assert key not in co[j]
        co[j][key]=v
    basis=[t**j for j in range(7)]+[u,u*u]
    M=[sum(R.from_dict(a1)*b1 for a1,b1 in zip(co[i:i+9],basis)) for i in range(0,36,9)]
    diff=g-sum(a1*b1 for a1,b1 in zip(M,six[2:]))
    m=diff.degrees()[-1]
    w,rem=divmod(clear(diff,r,m),clear(G[18],r,3))
    assert not rem
    V=O
    for i in range(m-3,0,-1):
        c1,rem=divmod(w.subs({'t':0}),(-rho)**i)
        assert not rem
        V+=c1*g**i
        w,rem=divmod(w-c1*(-r)**i,t)
        assert not rem
    V+=w
    A,rem=divmod(diff-V*G[18],t*g+r)
    assert not rem
    ts=t+(5*a*a+11*b+10*a**3+3*a*b)/2
    S1=sqrt(mul(Y,[I,a,b,t,d,L],5),5)
    ls=2*S1[5]+S1[4]+2*a**3+5*a*b+3*t+9*a*a+3*b+10*a+3
    data=[x.compose(ts,z,ls,d,g) for x in S[1:]+B[1:]+Q+six+[A/2,V]+M]
    assert sum(x*y for x,y in zip(data[-6:],data[-12:-6]))==g
    return data
if __name__=='__main__':
    data=forms()
    print('a=2 direct identity OK',[(x.degrees(),len(x))for x in data[-12:]])
    pk=[pack(work/f'slice{i}.spr',x) for i,x in enumerate(data)]
    text="""import SliceSystem
import Sparse
namespace MF01.Fibre.Slice
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def record : Table := ⟨
  """+',\n  '.join(pk)+'''⟩
theorem checked : Audit 0 0 record := by
  constructor <;> decide +kernel
#print axioms checked
end MF01.Fibre.Slice
'''
    Path('SliceData.lean').write_text(text,encoding='utf8',newline='\n')
