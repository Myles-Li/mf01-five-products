"""13-adic even infinity analysis for the (13,13) chart over F_13."""
from pathlib import Path
from math import comb
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import fmpq_mpoly_ctx,nmod_mat
from lastgate import forms,nmod_mpoly_ctx
from verify_ordinary27_zero import root
from agent_gate.finite169 import det,gcd_all,minors
from agent_gate.double169 import even_pair
if not __debug__:
    raise RuntimeError("enable assertions")

def red(v):
    return int(v.p)*pow(int(v.q),-1,13)%13

def tail(detail=False):
    T=fmpq_mpoly_ctx.get(('h','z'))
    h,z=T.gens()
    A=[sum(comb(13,k)*comb(26-2*k,i-2*k)*(-z*z)**k*(-h)**(i-2*k)
           for k in range(i//2+1))for i in range(27)]+[0*h]*5
    B=[A[0]]
    for i in range(1,7):
        B.append(-sum(A[j]*B[i-j]for j in range(1,i+1)))
    Y=[sum((13*(-1)**(12-i)*comb(12,i)*comb(2*i+1,32-j)*z**(24-2*i)*(-h)**(2*i+1-32+j)/(2*i+1)
           for i in range(13)if 2*i+1>=32-j),0*h) for j in range(32)]
    assert Y[7]==13*(h*0+1)/25
    Y[19]-=z**12
    assert all(not red(v) for f in Y for v in f.coeffs())
    def R(j,i):
        return sum(B[k]*A[j-i-k]for k in range(7-i))
    Gi=[-25*R(7,i)/13 for i in range(7)]
    assert Gi[6]==50*h
    assert all(int(v.q)%13 for f in Gi for v in f.coeffs())
    Q={}
    for j in range(9,32,2):
        for i in (0,2,4,6):
            r=R(j,i)+Gi[i]*Y[j]
            if j==i+13:
                r+=2*h**13
            x=r/13
            assert all(sum(m)==j-i and m[0]%2==1 for m in x.monoms())
            assert all(int(v.q)%13 for v in x.coeffs())
            Q[j,i]=x
    assert Q[9,6]==16*h*(575*h*h-3*z*z)/23
    assert not red(Q[17,6](1,1))
    rows=[]
    for i in (9,11,13,15):
        r=Q[i,6]
        rows.append([red(r(1,1)/13),red(r.derivative(1)(1,1)/2),red(Q[i,4](1,1)),red(Q[i,2](1,1))])
    assert rows==[[8,3,9,3],[9,2,3,6],[5,2,10,5],[8,12,4,3]]
    assert int(nmod_mat([r[:3]for r in rows[:3]],13).det())==11
    assert int(nmod_mat(rows,13).det())==11
    print("Long division with the independent g coefficient",rows)
    if detail:
        return Q,Gi

def gradient():
    T=nmod_mpoly_ctx.get(('a','b','c','v'),13)
    a,b,c,v=T.gens()
    I=a*0+1
    o=a*0
    P=[I,o,a,o,b,o,c]+[o]*25
    L={}
    for k in (3,5,7,9,11,13,15,17,19):
        Z=P[:]
        Z[k]+=v
        F,R,j,e,q=forms(Z)
        F.pop(18)
        B=root(root(Z,16),8)
        obs=list(F.values())+[w[i]for i in (1,2)for w in (j,e,q)]+[R[3],B[3],B[5]]
        L[k]=[f.derivative(3).subs({'v':0})for f in obs]
    L[0]=[r+a*y+b*z+c*w for r,y,z,w in zip(L[13],L[15],L[17],L[19])]
    L[1]=[r+c*y for r,y in zip(L[0],L[19])]
    F,R,j,e,q=forms(P)
    return (a,b,c,v),L,[j[0],e[0],q[0]],F[18]

def matrices():
    (a,b,c,v),L,C,F18=gradient()
    I=1+0*a
    assert F18==12*(a**3+2*a*b+7*c)*(a**3*c+3*a*a*b*b+2*a*b*c+b**3+10*c*c)
    keys=[(3,5,7,9,0,19),(3,5,7,9,11,1),(3,5,7,9,11,13),(3,5,7,9,11,13,1),(3,5,7,0,19)]
    for simple in (True,False):
        args=(I,b,-(I+2*b)/7,v) if simple else (b+2*I,2*b+I,b,v)
        sub=lambda f:f.compose(*args)
        j,e,q=map(sub,C)
        assert not q
        if simple:
            assert not j and e==9*I
            assert sub(F18.derivative(2)).subs({'b':0})
        else:
            assert j==3*(b-1)**5 and e==b**13
            R,S,B6=even_pair(b,I,infinity=True)
        for k,nums in enumerate(keys):
            N=[[sub(f) for f in row] for row in zip(*(L[i]for i in nums))]
            high=N[:5]
            if simple:
                A=high+[N[5],N[8]]
                B=high+[N[7],N[10]]
                if k<=2:
                    assert gcd_all(minors(A))==(b+4)**3
                    assert gcd_all(minors(B))==(b+4)**10
                elif k==3:
                    u,w=det(A),det(B)
                    assert u.subs({'b':0}) and not w.subs({'b':0}) and w.derivative(1).subs({'b':0})
                    print("Simple, b=0, extended determinants",u.subs({'b':0}),w.derivative(1).subs({'b':0}))
            else:
                extra=[e*R*(R*w-S*z)-(2*S-B6*R)*(S*E2-R*E3)for w,z,E2,E3 in zip(N[13],N[12],N[6],N[9])]
                A=high+[[e*p-j*q for p,q in zip(N[i],N[i+1])]for i in (5,8)]
                B=high+[N[11],extra]
                if k<=2:
                    assert gcd_all(minors(A))==b**[18,22,24][k]*(b-1)**6
                    assert gcd_all(minors(B))==b**[18,22,24][k]*(b-1)**[9,10,9][k]
                elif k==3:
                    assert det(A).subs({'b':6}) and det(B).subs({'b':6})
                    print("Double, r=6, extended determinants",det(A).subs({'b':6}),det(B).subs({'b':6}))
                else:
                    assert gcd_all(minors(high+[N[11]]))==b**10*(b-1)**9
        print("Rank checks OK", "simple" if simple else "double")
if __name__=='__main__':
    tail()
    matrices()
