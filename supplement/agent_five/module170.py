"""Eight generators over four free coordinate slots for the (10,17) quadratic quotient.
Run from MF-01 with Python assertions enabled and tmp/deps on PYTHONPATH.
No finite-field enumeration is used in the proof.
"""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.cut170 import T,z,a,b,c,d,e,g,h,F,L,j,eta,psi,chi,nil,one,wt,write13,sq,nonsquare
if not __debug__:raise RuntimeError("enable assertions")

def unit(variant=None):
 p=here/'unitM5.txt'
 old=p.read_bytes() if p.exists() else None
 write13(p,list(F.values())+[L[0],M5],wt)
 if old is not None:assert p.read_bytes()==old
 tag='down'+(variant or '')+'13'
 path=here/('unitM5_n39_'+tag+'.log')
 if variant is not None:
  out=subprocess.check_output(['tmp/'+tag+'.exe',str(p),'6','39','1','123456','7','eg:0605600'],text=True,timeout=27)
  path.write_text(out,encoding='utf8')
 else:out=path.read_text(encoding='utf-8-sig')
 assert 'pass 0 new 1717 terms 1701066 first 6' in out
 assert out.splitlines()[-1]=='variable 6 unit at weight 6'
 print('M5 is nonzero on the original open chart.')

def top(p,n):
 return T.from_dict({m:u for m,u in p.to_dict().items()if 2*m[4]+3*m[6]==n})
def wmax(p):return max((2*m[4]+3*m[6]for m in p.monoms()),default=-1)
def take(p,i,k):return p//(d**i*g**k)%d%g
def coeffZ(x,n):
 # Only polynomial exact divisions: no evaluation of 1/U or 1/Z0 at a point.
 y=x.compose(z,a,b,c-U/2,d,e,g)
 r,s=divmod(y-n,Z0)
 assert not s
 q=(x-n-r*Z0)//U
 assert x==n+q*U+r*Z0
 return q,r

M5=9*h[5]+3*h[1]*h[4]
U=F[9]//g
K2=3*z*z+3*z*a+10*a*a+2*b
Z0=5*z**3+3*z*z*a
sig=U+9*Z0
D0=9*U+6*Z0
assert F[17]//g**2==M5+K2*U
assert nonsquare(M5)==5*a*(b+1)
ee=e+(one-M5)/11
v=(z,a,b,c,d,ee,g)
assert M5.compose(*v)==1 and ee//d==7*z+9*a and not ee.degrees()[5]
def sub(P):return P.compose(*v)
P9=sub(F[9])
P17=sub(F[17]-K2*g*F[9])
P18=sub(F[18])
P19=sub(F[19]+(z+3*a)*F[18]/8)
P20=sub(L[0])
P21=sub(F[21])
Ppsi=sub(psi)
A9=take(P9,1,0)
assert P9==U*g+A9*d+take(P9,0,0)
assert P17//g**2==1
assert top(P17,7)==D0*d*d*g and wmax(P17)==7
assert top(P18,9)==8*g*(g**2-9*d**3) and wmax(P18)==9
assert top(P19,8)==-sig*d*(d**3+4*g**2) and wmax(P19)==8
assert top(P20,10)==9*d*d*(g**2-9*d**3) and wmax(P20)==10
lam=take(Ppsi,3,1)
assert top(Ppsi,9)==lam*d**3*g and wmax(Ppsi)==9

t=g*P19+sig*d*P18/2+10*d*d*P17-d**4*P9
theta=t-take(t,2,2)*P20/9
f5=take(theta,5,0)
assert wmax(theta)==10 and top(theta,10)==f5*d**5
X21=P21-take(P21,0,3)*P18/8
B8=X21-d*P17/3-5*d**3*P9
B8a=take(B8,4,0)
B8b=take(B8,1,2)
B8c=B8a+9*B8b
assert wmax(B8)==8 and top(B8,8)==B8a*d**4+B8b*g*g*d
A_U,A_Z=coeffZ(5*f5-2*B8c,9)
B_U,B_Z=coeffZ(A9-5*z*z*lam,-1)
assert A_U==2*z*z+11*z*a+8*a*a+3*b and A_Z==2*z*a+10*a*a+3*b
assert B_U==8*z*z+12*z*a+6*a*a+2*b and B_Z==11*z*z+11*z*a+2*a*a+3*b

V5=(d**2*g*P9-U*P20/9)/9
S5=-(d*P19+sig*4*P20/9)/11
Z5=(S5-V5)/9
assert wmax(V5)==10 and top(V5,10)==U*d**5
assert wmax(S5)==10 and top(S5,10)==sig*d**5
Y5=d*B8-B8b*P20/9
assert top(Y5,10)==B8c*d**5
D5=(5*theta-2*Y5-A_U*V5-A_Z*Z5)/9
assert wmax(D5)==10 and top(D5,10)==d**5
# Use lower coefficient of D5.
C33=(V5-U*D5)*9 # d² g P9 − U P20 /9 −9 U D5
C33-=take(C33,0,3)*P18/8
h33=take(C33,3,1)
assert not (h33-A9)%U
T9=d**3*P9
Z9=(d*P17-9*T9)/6
assert top(T9,9)==U*d**3*g and top(Z9,9)==Z0*d**3*g
Q9=-C33+(B_U+(h33-A9)//U)*T9+B_Z*Z9+5*z*z*Ppsi
assert wmax(Q9)==9 and top(Q9,9)==d**3*g

q8=take(Q9,1,2)
dg2=d*P17-D0*Q9+q8*((9-one*6/9)*d*g*P9-(one*6/9)*P19/4)
assert wmax(dg2)==8 and take(dg2,1,2)==one
BASIS=[one,d,d**2,d**3,d**4,g,d*g,d**2*g]
LEADS=[(d**5,D5),(d**3*g,Q9),(g**3,P18/8),(d*g**2,dg2)]
def priority(t):return 2*t[4]+3*t[6],t[6]
for mon,rel in LEADS:
 power=mon.monoms()[0]
 assert max(map(priority,(rel-mon).monoms()))<priority(power)

def reduce_small(p):
 # Each pass eliminates one maximal (d,g) monomial by a monic identity.
 # Only g^2 is replaced in a separate, final step.
 while True:
  terms={(power[4],power[6])for power in p.monoms()}
  changed=False
  for i,k in sorted(terms,key=lambda ik:(2*ik[0]+3*ik[1],ik[1]),reverse=True):
   for mon,rel in LEADS:
    s,t=mon.monoms()[0][4:7:2]
    if i>=s and k>=t:
     p-=take(p,i,k)*d**(i-s)*g**(k-t)*rel
     changed=True;break
   if changed:break
  if not changed:break
 p-=take(p,0,2)*P17
 out=[take(p,*mon.monoms()[0][4:7:2]) for mon in BASIS]
 assert p==sum(t*h for t,h in zip(out,BASIS))
 assert all(max(t.degrees()[4:])<=0 for t in out)
 return out

def matrices():
 return tuple([[*reduce_small(x*mon)]for mon in BASIS] for x in (d,g))

def recipe():
 # A row is a sum of products, starting each product with a scalar.
 from agent_five.four170_gate import pencil
 _,f0,_,delta,d2,d3,_,_=pencil()
 A,B,C,D,H,Z,K,Y=f0
 rows=[[(1,sub(p))] for p in [*F.values(),L[0],psi,chi]]
 rows+=[[(1,sub(j[0]),sub(eta[1])),(-1,sub(j[1]),sub(eta[0]))],
        [(4,sub(C),sub(C),sub(d3)),(-4,sub(C),sub(D),sub(d2)),(1,sub(A),sub(K),sub(d2),sub(d2))]]
 assert len(rows)==11 and all(p.degrees()[5]<=0 for row in rows for term in row for p in term[1:])
 return rows

def fibre(coords,x,rows=None):
 # Coordinates are FIELD elements of characteristic 13, x an indeterminate.
 # E.g., [nmod(i,13) for i in (1,2,3,4)], nmod_poly([0,1],13).
 # None is a proven excluded base, not an unknown branch.
 from functools import reduce
 from operator import mul
 def ev(p,v):
  powers=[[y**i for i in range(1+n)] for y,n in zip(v,p.degrees())]
  return sum((reduce(mul,(powers[i][k] for i,k in enumerate(t) if k),int(c))for t,c in p.to_dict().items()),0*v[0])
 vv=(*coords,0,0,0)
 uu,ss=ev(U,vv),ev(sig,vv)
 if not uu or not ss:return None
 gd=-ev(P9,(*coords,x,0,0))*(uu**-1)
 vs=(*coords,x,0,gd)
 poly=ev(P19,vs)
 assert poly.degree()==4 and poly[4]==-ss
 if rows is None:rows=recipe()
 for row in rows:
  value=sum(reduce(mul,(ev(k,vs)for k in term[1:]),term[0]) for term in row)
  poly=poly.gcd(value+x*0)
  if not poly.degree():break
 return poly,ev(ee,vs),gd
if __name__=='__main__':
 unit('cross' if '--cross' in sys.argv else '' if '--rerun' in sys.argv else None)
 print('Monic leading relations, term counts:',[len(p)for _,p in LEADS])
 D,G=matrices()
 print('Two 8 by 8 multiplication tables:',[sum(len(c)for row in mat for c in row)for mat in (D,G)])

