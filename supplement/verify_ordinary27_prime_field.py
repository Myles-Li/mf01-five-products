"""Ordinary endpoint orders (13-k,14+k) with prime-field coefficients.
The projective parameter is allowed to be in the algebraic closure.
"""
from collections import Counter
from itertools import product
from agent_gate.degree_one import at_infinity, lines, one, x, p, nmod_poly
from verify_ordinary27_zero import data_gen
if not __debug__:raise RuntimeError("enable assertions")
def split_first(k):
 T,F,*_=data_gen(k)
 def split(f):
  out={}
  for powers,c in f.subs({0:1}).to_dict().items():
   assert not powers[0]
   i,j=powers[5:]
   out.setdefault((i,j),{})[powers[:5]+(0,0)]=int(c)
  return {ij:T.from_dict(d)for ij,d in out.items()}
 J,U,V=(split(F[j])for j in (9,17,18))
 assert max(sum(i)for i in J)<=1
 assert max(sum(i)for i in U.keys()|V.keys())<=3
 return J,U,V

def candidates(k,C):
 J,U,V=split_first(k)
 t13=x**13-x
 for abcd in product(range(13),repeat=4):
  values=(1,)+abcd+(0,0)
  rhs={ij:int(q(*values))for ij,q in J.items()}
  for E,G in lines(rhs,C):
   if not E or not G:continue
   powers={ij:E**ij[0]*G**ij[1]for ij in U.keys()|V.keys()}
   def sub(f):
    return sum((int(q(*values))*powers[ij]for ij,q in f.items()),0*one)
   h=t13.gcd(sub(U)).gcd(sub(V))
   for t,m in h.roots():
    e,g=int(E(t)),int(G(t))
    assert m==1
    if e*g and (1+sum(abcd)+e)%13:
     C['first3']+=1
     yield abcd+(e,g)

def verify(k,pt,C):
 *abcde,g=pt
 Q=nmod_poly(abcde[::-1]+[1],13)
 P=x**(13-k)*(x-1)**(14+k)*Q+g*((x-1)**26-1)
 assert P(0)==0 and int(P(1))==(-g)%p
 S=at_infinity(P)
 B=at_infinity(S)
 G=S*S-P;J=B*B-S
 assert J.degree()<=6 and G.degree()<=13
 if G[13]:return
 C['first4']+=1
 L=G//B; L-=int(L[0])
 E=G-B*L
 if 2*L[3]!=B[7]*L[4]:return
 C['first5']+=1
 if E[7]!=E[8]*B[7]:return
 C['high']+=1
 def proj(T):
  A=T-int(T[8])*B
  assert A.degree()<=6
  return tuple(int(i)for i in (A[6],A[5],A[3]-7*B[7]*A[4]))
 j,t,q=map(proj,(J,E,L*L))
 pol=[4*a*x*x-4*b*x+c for a,b,c in zip(j,t,q)]
 H=pol[0].gcd(pol[1]).gcd(pol[2])
 print(k,pt,'L',L,j,t,q,'gcd',H,flush=True)
 if not any(j)or H!=one:C['left']+=1
 return pt

def check(k):
 C=Counter()
 points=[q for q in candidates(k,C) if verify(k,q,C)]
 assert sum(C[f]for f in ('solve_g','solve_e','constant_nonzero','zero_J'))==13**4
 print(k,dict(C),flush=True)
 return C,points
if __name__=="__main__":
 for k in (1,2,3):
  C,points=check(k)
  expected=((1660,122,8,1),(1669,145,13,1),(1683,128,8,0))[k-1]
  assert tuple(C[key] for key in ('first3','first4','first5','high'))==expected
  assert points==([(7,5,2,1,6,2)],[(1,10,12,9,7,8)],[])[k-1]
  assert C['left']==0
 print("No ordinary score >=170 with all coefficients reducing into F13.")

