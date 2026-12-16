"""The branch N=X^2+1 with z nonunit, independent 13-adic coefficient."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
if not __debug__:
    raise RuntimeError("enable assertions")
from math import comb
from flint import nmod_poly
X=nmod_poly([0,1],13)
Y=X*X+1
Q=Y**7
P=X**13*Y
H=X**25
k=int((H%Q)[11])*pow(int((P%Q)[11]),-1,13)%13
assert k==4
g=-H+k*P
w=sum(((comb(13,i)//13)%13)*X**(2*i) for i in range(1,13))*Y
gr=(k*X**14-(g//Q)*7*X*Y**6)%Q
gs=(2*P*k*X-(g//Q)*Q*X)%Q
assert g%Q==X**13+8*X**9+7*X**7+11*X**5+3*X**3+2*X
for i,a in [(12,[6,12,5]),(10,[3,0,7]),(8,[6,9,3])]:
 assert [f[i]for f in (gr,gs,w%Q)]==a
print("Inner coefficients and three derivatives checked")
K=X**7-3*X**5+6*X**3-10*X
J=K*K-Q
Kd=7*X*Y**6//(2*K)
Uf,Ef=divmod((g%Q)-X**13,K)
r=(-5*pow(6,-1,13))%13
F1=r*gr+w%Q
Qd,Ed=divmod(F1-r*Kd*Uf,K)
T0=int(Qd[3])*pow(int(Uf[2]),-1,13)%13
assert J.degree()==6 and J[6]==9
assert Uf==8*X*X+5 and Ef==4*X**5+X**3
assert r==10 and T0==3 and Ed[6]==3 and 74*T0%13==1
print("b=10 E6 =",Ed[6],"gate requires",74*T0%13)
from frob_square import *
T=nmod_mpoly_ctx.get(('r',),13);x,=T.gens();I=0*x+1;O=0*x
a=I;b=6*I;c=0*x
F,j,Et,pr,V=square_obst(a,b,c,'direct')
_,_,_,_,_,_,_,last=square_obst(a,b,c,True)
W=[[O]*k+[I]+[O]*(12-k) for k in (12,11,10,9,8)]
Z=[pr(f)for f in W]
K,L,Es=[z[0]for z in Z],[z[1]for z in Z],Et[:]
D2=product_poly([c,b,a,I],[c,b,a,I])
pr(D2+[O]*6)
M=Et[-1]
p=determinant(K[:2])
z=[r+t*x+u*0*x for r,t,u in zip(K[2],K[3],K[4])]
co=[determinant([K[1],z]),determinant([z,K[0]]),p,p*x,p*0*x]
ll=[sum(r*s for r,s in zip(z1,co))for z1 in zip(*L)]
e=[sum(r*s for r,s in zip(z1,co))for z1 in zip(*Es)]
q=last(ll)
def d(A,B):return determinant([A,B,M])
R=d(j,q)**2-4*d(j,e)*d(e,q)


assert R==10*x**4+3*x**3+12*x
assert d(j,q)==7*x*x+3*x+5 and d(j,e)==11*x+12 and d(e,q)==8*x+10
assert R.gcd(d(j,q))==x-2
print("b=6 projected R",R,"d(j,q)",d(j,q))
from frob_square import *
T=nmod_mpoly_ctx.get(('x',),13);t,=T.gens()
I=t**0;O=0*t
def ob(b1,s1):
 F,j,M,S,Mfull,pr,last=quad_obst(I-35*t,6*I+b1*t,t,O,'direct',5*t)
 cols=[pr([O]*k+[I])for k in (12,11,10,9,8,7)]
 K,L,Es=[z[0][-2:]for z in cols],[z[1]for z in cols],[z[2]for z in cols]
 p=determinant(K[:2])
 co0=[I,2+s1*t,6*t,5*t]
 z=[sum(r*s for r,s in zip(z1,co0))for z1 in zip(*K[2:])]
 co=[determinant([K[1],z]),determinant([z,K[0]])]+[r*p for r in co0]
 ll=[sum(r*s for r,s in zip(z1,co))for z1 in zip(*L)]
 e=[sum(r*s for r,s in zip(z1,co))for z1 in zip(*Es)]
 q=last(ll)
 def d(A,B):return determinant([A,B,M])
 return [h%t**2 for h in [F,d(j,q),d(e,q)]]

assert ob(0,0)==[5*t,2*t,12*t]
assert ob(1,0)==[7*t,7*t,12*t]
assert ob(0,1)==[5*t,7*t,7*t]
assert ob(4,5)==[O,8*t,O]
print("b=6 two-layer lift rejected")
