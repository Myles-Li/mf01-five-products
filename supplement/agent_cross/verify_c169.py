"""Finite chart C. Rank identities over polynomial rings, no sampling."""
from fractions import Fraction
from odd169 import *

def tail():
    q=[Fraction(1)]
    for i in range(1,8):q.append(-q[-1]*(Fraction(13,2)+1-i)/i)
    g=[(-1)**i*comb(13,i)-sum(q[j]*q[i-j]for j in range(8)if 0<=i-j<8)for i in range(15)]
    assert not any(g[:8])
    z=[r.numerator*pow(r.denominator,-1,169)%169 for r in g[8:]]
    print('gamma_8 .. gamma_14 mod 169',z)
    assert z==[104,130,117,91,13,168,0]

def verify():
    t,w,v,h=nmod_mpoly_ctx.get(('a','b','c','s'),13).gens()
    U=t+1
    _,R=universal(2*t-1,t*t-2*t,-t*t,h,ys=(15,14,13,6,5))
    assert 2*(R[0][0]+U*R[0][1])==11*U**4
    T=select(R,[2,5,3,4,6])
    H=T[1:5]
    assert H[0][0]==-U**6 and H[0][1]==0 and H[1][1]==-1+0*t
    P=[0*t]*33
    for k,c in ((16,t**0),(15,2*U),(14,U**2),(6,v),(13,h)):
        for i in range(k+1):P[32-2*i]+=comb(k,i)*(-1)**(k-i)*c
    F,L,J,E,Q=forms(P[:32])
    assert F[18].derivative(3).subs({'s':0})==-U**6
    L,J,E,Q=([f.subs({'s':0})for f in r]for r in (L,J,E,Q))
    assert L==[-v,0*t,(7*t+9)*v,0*t]
    assert J[0]==10*U**5 and E[0]==6*U**3*v and Q[0]==5*U*v**2
    assert 4*w*w*J[0]-4*w*E[0]+Q[0]==U*(U*U*w+4*v)*(U*U*w+11*v)
    print('Jacobian and even gate OK')
    def certify(name,rows,cols,expect):
        f=gcd_all(minors(select(rows,cols)))
        assert f==expect
        print(name,str(f.factor()))
    X=[0,1,2,4]
    certify('I,C6',H,[0,1,2],U**6)
    certify('I,D',H,[0,1,4],U**6)
    certify('I,C6,D',H,X,U**6*(t**3+3*t*t+10*t+5))
    certify('I,C6,D,L1',H+[T[5]],X,U**6)
    certify('I,C6,D,e2,e3',H+T[8:10],X,U**6)
    certify('I,C6,D,ratio',H+[[y+(7*t+9)*x for x,y in zip(T[8],T[9])]],X,U**6)
    for beta in (4,11):
        K=H+[[U*U*c*x+2*beta*y for x,y in zip(T[5],T[i])]for i,c in [(8,0*t-1),(9,7*t+9)]]
        certify('I,C6,C5,D,beta='+str(beta),K,range(5),U**6)

if __name__=='__main__':
    tail(); verify()
