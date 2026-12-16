from finite168a import *
from flint import nmod_mat
D0=[I*10,I*12,I*3,I]
def special(D,g,u,m,l):
 c,b,a,_=D
 W=[I*(pow(i//2,-1,13)if i and not i%2 else 0)for i in range(25)]
 A=[I/(2*c[0])]
 for i in range(1,13):A.append(-conv(A,D0,i)/D0[0][0])
 V=[(-1)**(i+1)*I for i in range(26)]
 U=prod(A,V[13:],12)
 T=lin(g,A,u,U)
 S=T+D
 B=root(S[::-1],8)
 F=conv(B,B,9)-S[7]
 N=lin(I,prod(D,D),2*I,[conv(D,T,j+13)for j in range(7)])
 G=lin(-m,prod(A,A,12),l,prod(W,N,12),I,V[:13],-2*g,prod(A,U,12),-u,prod(U,U,12))
 h,L,E1=quot(B,G);E=lin(I,proj(B,[o,o]+N[::-1]),-u,E1)
 return [F,*h,*par(E,sq(B,L))]
def jac():
 J=[]
 for i in range(7):
  D=[f+(t**2 if j==i and i<3 else o)for j,f in enumerate(D0)]
  assert D[3]==I
  J.append([int(y[2])for y in special(D,*[t**2 if i==k else o for k in range(3,7)])])
 R=[int(y[2])for y in special([f+(t if j<2 else o)for j,f in enumerate(D0)],o,o,o,o)]
 print('jac',J,'rhs',R)
 assert nmod_mat(J,13).rank()==5 and R==[0]*5
 A,r=nmod_mat([r+[int(i in (3,4))]for i,r in enumerate(J)]+[R+[-8]],13).transpose().rref()
 print(A)
 assert r==6 and A.tolist()==[[1,12,0,0,0,0,0,12],[0,0,1,0,0,0,0,10],[0,0,0,1,0,0,0,4],[0,0,0,0,1,0,0,1],[0,0,0,0,0,1,0,5],[0,0,0,0,0,0,1,4]]
 g,u,m,l=[-int(A[i,7])%13 for i in range(2,6)]
 assert (g,u,m,l)==(9,12,8,9) and (g*g-m*u)%13!=0
B,j,N,E,colors=vals(D0)
assert [quot(B,c)[0]for c in colors]==[[4,8],[11,9],[0,0]]
G=lin(7*I,colors[0],I,colors[1],t,colors[2])
h,L,_=quot(B,G)
assert h==[o,o] and par(E,sq(B,L))==[9*t+2,6*t+4]
jac()
from finite168a import *
def summary(D,V0,sign=1):
 B,j,N,E,(_,K,V)=vals(D)
 V=[v*sign**k for k,v in enumerate(V)]
 rows=[quot(B,col)[0]for col in [V0,K,V]]
 v=cross(*zip(*rows))
 G=lin(v[0],V0,v[1],K,v[2],V);h,L,_=quot(B,G)
 print('D',D,'j',j,'E',E,'h',rows,'v',v,'par',par(E,sq(B,L)))
 return v,par(E,sq(B,L))
for a in [-3,5,-2]:
 a=I*a;b=-1-a
 D=[o,b,a,I]
 v,p=summary(D,[o]*11+[b,-2*a]);assert all(v) and any(p)
D=[o,o,I,I]
v,p=summary(D,[o]*9+[I,11+8*t,3+t,9+12*t+12*t**2+2*t**3],-1)
assert common(v)==1 and common(p)==1
v,p=summary(D,[o]*12+[I],-1);assert any(p)
for label,D in paths():
 B,j,N,E,colors=vals(D)
 assert trim(common(par(E,j)),D[0])==1
 F,v=obs(D)
 assert not F[0] and trim(common(v),D[0])==(t-3 if label=='q' else I)
 h=trim(common(F[1:]),D[0]*common(v))
 assert h.gcd(v[0]*v[1]*v[2])==1
 print(label,'regular',h)
 if label in ('d','r'):assert h==1
assert (3*t*t+8*t+9).gcd(2*t*t+12*t+5)==1
from flint import nmod_mpoly_ctx
c,b,a=nmod_mpoly_ctx.get(('c','b','a'),13).gens()
import finite168a
finite168a.I=c**0;finite168a.o=c*0
B=root([c**0,a,b,c],8);F=conv(B,B,9)
disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
assert F==-16*(a**3+2*a*b+7*c)*disc
print('verified A')
