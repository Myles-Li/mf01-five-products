"""Odd coefficients at an even boundary point via the translated Hermite parametrization."""
from math import comb
from flint import fmpq_mpoly_ctx,fmpq
from functools import lru_cache
@lru_cache(None)
def tail():
    T=fmpq_mpoly_ctx.get(('h','z'));h,z=T.gens()
    A=[sum(comb(13,k)*comb(26-2*k,i-2*k)*(-z*z)**k*(-h)**(i-2*k)for k in range(i//2+1))for i in range(27)]+[h*0]*5
    B=[A[0]]
    for i in range(1,7):B.append(-sum(A[j]*B[i-j]for j in range(1,i+1)))
    Y=[sum((13*(-1)**(12-i)*comb(12,i)*comb(2*i+1,32-j)*z**(24-2*i)*(-h)**(2*i+1-32+j)/(2*i+1)for i in range(13)if 2*i+1>=32-j),h*0) for j in range(32)]
    R={}
    for i in range(7):
        g=-2*z*sum(B[k]*(z+h)**(6-i-k)for k in range(7-i))
        for j in range(7,32):
            R[j,i]=sum(B[k]*A[j-i-k]for k in range(7-i))+g*Y[j]
    return T,R
def red(x):
    if not x:return 0
    return int(x.p)*pow(int(x.q),-1,13)%13
def val(x):
    if not x:return 999
    v=0
    while not x.p%13:x=x/13;v+=1
    return v
if __name__=='__main__':
    T,R=tail();h,z=T.gens()
    for i in [6,4,2,0]:
        for j in [7,9,11,13]:
            f=R[j,i]
            print(i,j,'val1',val(f(1,1)),val(f(fmpq(-1,25),1)), 'der',val(f.derivative(0)(1,1)))

def gradient():
    from frob13 import nmod_mpoly_ctx,forms
    T=nmod_mpoly_ctx.get(('a','b','c','s'),13);a,b,c,s=T.gens()
    o=0*a;one=o+1
    base=[one,o,a,o,b,o,c]+[o]*25
    L={}
    for j in (3,5,7,9,11,13,15,17,19):
        V=base[:];V[j]+=s
        G,X,J,E,Q=forms(V)
        h=G.pop(18).subs({'s':0})
        L[j]=[f.derivative(3).subs({'s':0})for f in list(G.values())+[w[i]for i in (1,2)for w in (J,E,Q)]]
    L[0]=[r+a*y+b*z+c*w for r,y,z,w in zip(L[13],L[15],L[17],L[19])]
    L[1]=[r+c*y for r,y in zip(L[0],L[19])]
    return T,h,L,[w[0].subs({'s':0})for w in (J,E,Q)]
def check_grad():
    from frob_square import determinant,quad_lambda
    T,h,L,J=gradient();a,b,c,s=T.gens();one=0*a+1
    for nums in [(3,5,7,0,19),(3,5,7,9,1),(3,5,7,9,11)]:
        Y=[list(r)for r in zip(*(L[i]for i in nums))]
        for W in [(one,b,-(one+2*b)/7,s),(2+b,1+2*b,b,s)]:
            assert not h.compose(*W)
            H=[[f.compose(*W)for f in r]for r in Y]
            d=determinant(H[:5])
            print(nums,W[0],d.factor())
            for v in quad_lambda(H[:5]):
                u=[sum(f*t for f,t in zip(r,v))for r in H[5:]]
                d=d.gcd(determinant([[j.compose(*W)for j in J],u[:3],u[3:]]))
            print('with delta',d.factor())

