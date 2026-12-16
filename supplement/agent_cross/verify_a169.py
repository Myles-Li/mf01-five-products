"""Check the 169 finite chart A = Y^3+VY (V != 0) using raw polynomial coefficients."""
from odd169 import *
from flint import fmpq_mpoly_ctx

def char0():
    t,w,c,s=fmpq_mpoly_ctx.get(('a','b','c','s')).gens()
    one=1+0*t
    def derive(cols):
        P=[0*t]*33
        for k,d,y in [(16,one,0),(14,t,0)]+cols:
            for i in range(k+1):P[32-2*i-y]+=comb(k,i)*c**(k-i)*d
        H,L,J,E,Q=forms(P[:32])
        d=lambda f:f.derivative(3).subs({'s':0})
        return {i:d(f)for i,f in H.items()},[d(4*w*w*x-4*w*y+z)for x,y,z in zip(J,E,Q)]
    h,G=derive([(10,35*t*t*s,1),(14,-48*s,1)])
    D=(5*t**4-64*w)*(7*t**4+64*w)
    assert not any(h.values()) and G[1]==7*t**2*D/4096 and G[2]==2*c*G[1]
    h,G=derive([(12,7*t*s,1),(14,8*s,1)])
    assert not any(h.values()) and not any(G)
    h,G=derive([(13,s,0)])
    k,F=derive([(11,s,0)])
    assert h[18]==5*t**3/16 and k[18]==-3*t*t/8
    assert h[18]*F[0]-k[18]*G[0]==t**3*D/65536
    print('Q[t,w,c] two odd kernels and coupled even gate OK')

def char13():
    (t,w,v),((j,e,q,r,l,c),R)=get('A')
    assert not j and not e and not q and r==10*t**5
    def gate(R,w):
        return R[:5]+[[4*w*w*x-4*w*y+z for x,y,z in zip(R[i],R[i+2],R[i+4])]for i in [6,7]]
    cols=[0,1,5,3,6]
    H=select(gate(R,w),cols)
    a,b,c=[det(H[:4]+[row])for row in H[4:]]
    assert a==8*t**7*(t+8)*(t*t+3*t+10)
    res=b.resultant(c,1)
    assert res%(t+8)==10 and res%(t*t+3*t+10)==3*t+10
    assert (3*t+10).gcd(t*t+3*t+10)==1
    I=select(R[:5]+[R[6],R[7]],cols)
    assert gcd_all([det(I[:4]+[row])for row in I[4:]])==t**5
    print('I,B,D H-det',a.factor(),'resultant residues',res%(t+8),res%(t*t+3*t+10),'infinite gcd',t**5)
    u=t.context().gens()[3]
    _,R=universal(0*t-3,t+3,-t-1,u,ys=(14,13,11,9))
    cols=[0,1,4,2,3,5]
    for m in (7,8):
        H=select(gate(R,m*t**4),cols)
        assert det(select(H[:5],range(5)))==3*t**9
        b,c=[det(H[:5]+[row])for row in H[5:]]
        assert b.gcd(c)==t**13
        print('I,B,C9,D w=',m,'H-det',3*t**9,'last pair gcd',b.gcd(c))
    r=-4*pow(3,-1,13)
    odd=lambda k:sum(-pow(k,-1,13)*comb(k,i)*2**i*r**((k-i)//2)for i in range(1,k+1,2))%13
    even3=(-pow(3,-1,13)*(r+12))%13
    assert [odd(k)for k in (3,4,5)]==[0,12,3] and even3==8
    print('lowest coefficients',0,12,3,8)

if __name__=='__main__':
    char0();char13()
