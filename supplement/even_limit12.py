"""Tests at Z=0, q1=0 and even part q2,q4,q6. Rational elimination."""
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
from functools import lru_cache
from math import comb
from lastgate import forms
ctx.threads=1
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*c*det([r[:j]+r[j+1:]for r in M[1:]])for j,c in enumerate(M[0]))
def minors(M):
    for I in combinations(M,len(M[0])):yield det(I)
def inputs():
    R=fmpq_mpoly_ctx.get(('a','b','c','u','v','t','i','j','r'))
    a,b,c,u,v,t,i,j,r=R.gens();z=a*0
    P=[z+1,z,a,u,b,v,c,t,z,i,z,j,z,r]+[z]*18
    F=forms(P)[0]
    T=fmpq_mpoly_ctx.get(('a','b','c','h'));a,b,c,h=T.gens();Z=a*0
    U=(a,b,c,Z,Z,Z,Z,Z,Z)
    M=[[f.derivative(j).compose(*U)for j in range(3,9)]for d,f in F.items()if d!=18]
    H=F[18].compose(*U)
    A=[sum(comb(11,m-l)*comb(13,l)*(1-h)**(m-l)*(-1-h)**l for l in range(m+1))for m in range(14)]
    B=[A[0]]
    for m in range(1,8):B.append(-sum(B[i]*A[m-i]for i in range(m)))
    D={(j,i):sum(B[l]*A[j-i-l]for l in range(8-i))*(32-i)/(32-j) for j in (9,11,13)for i in (2,4,6)}
    return T,M,H,D
def smallinfo(f):
    if not f:return 'zero'
    return f.degrees(),[(v.degrees(),e)for v,e in f.factor()[1]]
if __name__=='__main__':
    T,M,H,d=inputs();a,b,c,h=T.gens();z=a*0;one=z+1
    A=d[9,6]
    print('A',A.factor())
    print('A and d94 or d116',A.gcd(d[9,4]*d[11,6]))
    minors4=list(minors([row[:4]for row in M]))
    K=z
    for f in minors4:K=K.gcd(H.resultant(f,2))
    print('R',K.factor())
    for x,y in [(0,10),(1,1/4)]:
        vals=(z+x,one*(int(y*4))/4,c,h)
        L=H.compose(*vals)
        for f in minors4:L=L.gcd(f.compose(*vals))
        print('rank4',x,y,L.factor())
    K=715-4004*b+6160*b*b-2240*b**3
    m5=det([row[:5]for row in M])
    print('rank5',K.gcd(m5.compose(one,b,z,h)))
    U=[row[:3]+[row[3]*b*d[9,4]+row[4]*c*d[11,6]]for row in M]
    L=H.resultant(m5,2)
    for f in minors(U):
        v=A.resultant(f,3)
        L=L.gcd(H.resultant(v,2))
        print('limiting',smallinfo(L))
        if L.degrees()[1]<21:break
    R=A*d[11,4]-d[11,6]*d[9,4]
    J=A*d[11,2]-d[11,6]*d[9,2]
    V=A*d[13,4]-d[13,6]*d[9,4]
    print('R',R.factor(),'J',J.factor(),'V',V.factor())
    N=det([row[:4]+[row[4]*a*J+row[5]*b*V]for row in M]).compose(one,b,z,h)
    print('common',K.resultant(N,1).gcd(R).factor())
