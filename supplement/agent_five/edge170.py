"""Finite e*g=0 boundary for (10,17) in equal characteristic 13.
From MF-01 run python -B agent_five/edge170.py with tmp/deps on PYTHONPATH.
This file never uses an assumption on the last gate or the residue degree.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from agent_five.quad170 import independent
from verify_ordinary27_zero import data_gen,conv,prod,root
from verify_finite27_square import cols,endpoint,strip,kernel6,a as A,b as B
from frob_square import determinant
from flint import nmod_mat,nmod_mpoly_ctx
from itertools import combinations
if not __debug__:raise RuntimeError('enable assertions')

T,F,L,J,E,q,P=data_gen(3)
z,a,b,c,d,e,g=T.gens()
unit=z**0;zero=0*z
assert {**F,20:L[0]}==independent(T)
assert list(F)==[9,17,18,19,21,25]

def jac(pt):
 assert all(not r(1,*pt)for r in F.values())
 return nmod_mat([[int(r.derivative(j)(1,*pt))for j in range(1,7)]for r in F.values()],13)

def isolated():
 assert jac((10,10,4,7,12,0)).det()==7
 p=(2,8,11,6,0,7)
 U=jac(p)
 v=[10,6,11,0,9,1]
 w=[9,12,10,6,7,1]
 assert U.rank()==5
 assert not any((U*nmod_mat([v],13).transpose()).entries())
 assert not any((nmod_mat([w],13)*U).entries())
 def dir_v(h):return sum(x*h.derivative(i+1)for i,x in enumerate(v))
 assert int(dir_v(dir_v(sum(x*y for x,y in zip(w,F.values()))))(1,*p))==2
 print("Isolated outer points: Jacobian det 7; rank 5 and projected second derivative 2.")

def deep_set():
 S={i:r.subs({'z':1,'e':0,'d':0,'c':0})for i,r in F.items()}
 assert S[17].subs({'a':-2})==5*(b-1)**2
 assert S[18].subs({'a':-2,'b':1})==8*g**3
 assert not S[9]%(a+2)
 p=S[9]//(a+2)
 assert p.compose(z,a,a**2/4,c,d,e,g)==(a+2)**2*g
 B0=a*a+9*b
 R=[]
 for i in (17,18,19):
  r=p.resultant(S[i],6)
  assert not r%B0
  R.append(r//B0)
 assert R[0].resultant(R[1],2).gcd(R[0].resultant(R[2],2))==(a+1)**40*(a+2)**53
 assert R[0].subs({'a':-1}).gcd(R[1].subs({'a':-1}))==(b+3)**3
 assert all(not r.compose(unit,-2*a,a*a,zero,zero,zero,zero)for r in F.values())
 print("c=d=e=0 forces (a,b,g)=(-2u,u^2,0).")

def deep_arcs():
 def red(r):return r.compose(unit,-2*a,a*a,zero,zero,zero,zero)
 U=[[red(r.derivative(i))for i in range(2,7)]for r in F.values()]
 f=zero
 for rows in combinations(U,5):f=f.gcd(determinant(rows))
 assert f==(a-1)**2*(a-7)**13
 for v in (1,7):
  W=nmod_mat([[int(r(0,v,0,0,0,0,0))for r in row[1:]]for row in U],13)
  N=nmod_mat(W.tolist()[:4],13)
  assert N.det()==(1 if v==1 else 2)
  left=[[2,0,1,0,1,0],[5,2,7,0,0,1]]if v==1 else [[3,11,2,1,1,0],[5,9,2,7,0,1]]
  assert not any((nmod_mat(left,13)*W).entries())
  vals=[r.compose(unit,-2*(a+v),(a+v)**2+b,zero,zero,zero,zero)for r in F.values()]
  # a now denotes t, b denotes s. Only the leading Newton polygon is needed.
  w1,w2,cap=(1,2,5)if v==1 else(3,13,52)
  trunc=[T.from_dict({m:c0 for m,c0 in r.to_dict().items()if w1*m[1]+w2*m[2]<=cap})for r in vals]
  assert all(not r%b for r in vals)
  if v==1:
   p,q,y=a*a*b,b*b,a*b*b
   assert trunc==[0,6*p+5*q,p+3*q+10*y,6*p+5*q+3*y,0,0]
   mat=nmod_mat([[1,3,10],[6,5,5]],13)
   assert nmod_mat([[1,10],[6,5]],13).det()==10
   columns=(p,q,y)
   assert not (p+3*q).compose(z,a,4*a*a,c,d,e,g)
  else:
   p,q=a**13*b,b**4
   assert trunc==[2*q,3*p,7*p,3*p,0,0]
   mat=nmod_mat([[11,6],[10,10]],13)
   assert mat.det()==11
   columns=(p,q)
  assert [sum(x*r for x,r in zip(row,trunc)) for row in left]==[sum(x*r for x,r in zip(map(int,row),columns))for row in mat.tolist()]
 print("Line of deep points: gcd of transverse minors (u-1)^2 (u-7)^13; exceptional expansions OK.")

def square_ranks():
 # m_1 denotes the endpoint at 1 and m_0 the endpoint at 0.
 # In equal characteristic h10=0 exactly for the one-term factor at 1.
 S=cols(10)
 F0,G=S[0],S[2]
 M=[[row[i]for i in (0,1,2,4)]for row in G]
 d1,d2=determinant(M[:4]),determinant(M[:3]+M[4:])
 assert F0.resultant(d1,2).gcd(F0.resultant(d2,2))==A+5
 assert F0.subs({'a':-5}).gcd(d1.subs({'a':-5}))==1
 for m1,m0 in [(1,0),(0,1)]:
  ids,f,j,G,L,E,last=endpoint(10,m1,m0)
  if not m1:
   assert ids==([10,13],[7,8])
   G=[[row[i]for i in (0,1,3,4,5)]for row in G]
  else:assert ids==([11,12,13],[])
  assert determinant(G).gcd(strip(f))==1
 assert endpoint(10,2,0)[1]==11 and endpoint(10,0,2)[1]==6
 ids,f,j,G,L,E,last=endpoint(10,1,1)
 assert not f and ids==([11,12,13],[7,8])
 assert kernel6(G,L,E,last)[0]==[0,6,6,12,2,12]
 print("Square directions without both endpoints eliminated; joint kernel (0,6,6,12,2,12).")

def local_roots():
 # Left normalized U=1+a*T+b*T^2.
 L=root([unit,a,b],8)
 F4=root(L,4)[4]
 f=a*(a**4+7*a*a*b+4*b*b)
 k=7*b*(a**4+6*a*a*b+2*b*b)
 assert L[7]==(a*a-4*b)*f and L[8]==(a*a-4*b)*k
 assert F4==2*(a**4+11*a*a*b+3*b*b)
 for v in (a*a-4*b,k,F4):
  assert v(0,0,1,0,0,0,0)
  assert v.subs({'a':1}).gcd(f.subs({'a':1}))==1
 # Right normalized U=1+a*T+b*T^2+c*T^3.
 U=[unit,a,b,c]
 H=root(U,20)
 D=root(H,6)
 assert not H[10].subs({'b':0,'c':0}) and H[13].subs({'b':0,'c':0})==6*a**13
 disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
 assert not H[11]%disc and not H[12]%disc
 p,q=H[11]//disc,H[12]//disc
 def double(r):return r.compose(z,a+2*b,2*a*b+b*b,a*b*b,d,e,g)
 assert double(p)==8*b**2*(a-b)**3
 assert double(H[13])==6*a**13 and double(D[6])==2*(a+3*b)*(a-b)**5
 def dep(r):return r.compose(z,3*a,3*a*a+b,a**3+a*b+c,d,e,g)
 assert dep(disc)==9*b**3+12*c*c
 assert dep(p)==4*a*a*c+4*a*b*b+3*b*c
 assert dep(q)==9*a**3*c+7*a*a*b*b+4*a*b*c+8*b**3+4*c*c
 assert dep(D[6])==a*b*c+3*b**3+6*c*c
 # The order-seven coefficients of the two remainders in the J equation.
 B0=a**3*(a-1)**5
 assert ((B0**2//a**4)%B0)//a**7==12
 assert ((B0**2//(a-1)**6)%B0)//a**7==1
 print("Double endpoint: discriminant, two scales, and J7 remainder coefficients 12,1 verified.")

if __name__=='__main__':
 isolated()
 deep_set()
 deep_arcs()
 square_ranks()
 local_roots()
