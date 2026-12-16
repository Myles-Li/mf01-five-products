"""Weighted AP branch at infinity for 169. Formal rational equalities and F13 leading layers."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import ctx,nmod_poly
from agent_gate.infinite169 import tail,red
from math import comb
ctx.threads=1
if not __debug__:raise RuntimeError("assertions required")
from lastgate import forms,nmod_mpoly_ctx
from flint import fmpq_mpoly_ctx,fmpq_mat
T=fmpq_mpoly_ctx.get(('h','c','d','z','l','v','t'))
h,c,d,z,l,v,t=T.gens()
o=0*h;I=o+1
keys=[2,3,5,9,13]
def cut(P,n):
 return T.from_dict({m:y for m,y in P.to_dict().items() if m[6]<=n})
def wt(P,n):
 return T.from_dict({m[:6]+(0,):y for m,y in P.to_dict().items() if m[6]==n})
def res(Q0,H,n):
 Q=Q0[:]
 for j in range(7):Q[13+j]=cut(Q[13+j]+H*Q[j],n)
 def prod(X,Y,k):return cut(sum((X[j]*Y[k-j]for j in range(max(0,k+1-len(Y)),min(k+1,len(X)))),o),n)
 def root(X,d):
  A=[X[0]]
  for i in range(1,d+1):A.append((X[i]-prod(A,A,i))/2)
  return A
 S=root(Q,16);B=root(S,8)
 J={j:prod(B,B,j)-S[j] for j in range(9,14)}
 G=[prod(S,S,i)-Q[i] for i in range(30)]
 L=[]
 for i in range(4):L.append(G[20+i]-prod(L,B,i))
 E=[G[24+i]-prod(L,B,4+i) for i in range(6)]
 j=[J[i]for i in (10,11,13)]
 e=[cut(E[i]-E[0]*B[i],n) for i in (2,3,5)]
 q=[cut(prod(L,L,i)-L[0]*L[0]*B[i],n) for i in (2,3,5)]
 return [G[18],G[19],J[9],G[17],L[1],E[1]],j,e,q
def jac():
 A=[]
 for k in keys:
  Q=[I,o,o,o,I]+[o]*27
  if k!=13:Q[k]=t
  F=res(Q,t if k==13 else o,1)[0]
  A.append([wt(q,1).to_dict().get((0,)*7,0)for q in F])
 M=fmpq_mat(A).transpose()

 N=fmpq_mat([r[:5]for r in A]).transpose().inv()

 return N
N=jac()
def solve(Q,n):
 H=o;Q9=Q[9]
 Q[9]=o
 for m in range(1,n+1):
  F=res(Q,H,m)[0]
  f=[wt(u,m)for u in F]
  v=[-sum(N[i,j]*f[j]for j in range(5))*t**m for i in range(5)]
  H+=v[4]
  for i in range(4):Q[keys[i]]+=v[i]
 F,j,e,q=res(Q,H,n)
 assert all(not u for u in F[:5])
 return Q[9]-Q9,H,F[5],list(zip(j,e,q)),Q

def coeff(f,m):
 return T.from_dict({j:q for j,q in f.to_dict().items() if j[6]==m})
def modular(f,m):
 U=nmod_mpoly_ctx.get(('h','c','d','z','l','v','t'),13)
 return U.from_dict({j[:6]+(0,):red(q)for j,q in f.to_dict().items() if j[6]==m})
def test():
 U=nmod_mpoly_ctx.get(('h','c','d','z','l','v','t'),13)
 X,C,D,Z,L,V,_=U.gens()
 def result(R,i,w):
  a,b,k=R[i]
  return 4*w*w*a-4*w*b+k
 # Independent seventh, eighth, tenth, eleventh, thirteenth columns
 Q=[I,o,o,o,I,o,c*t**2,d*t**3,h*t**4,o,l*t**6,z*t**7,o,v*t**9]+[o]*18
 W,H,F,R,sol=solve(Q,9)
 assert not cut(H-8*F,9)
 assert not cut(F,8)
 for i,n in enumerate((6,7,9)):
  assert all(not cut(q,n-1) for q in R[i])
 for w,alpha in [(5*I/64,1),(-7*I/64,7)]:
  assert not wt(result(R,0,w),6)
  assert not wt(result(R,1,w),7)
  assert not wt(result(R,2,w)+alpha*F/32,9)
 assert modular(result(R,2,10)-6*F/8,9).subs({'c':0,'d':0})==4*V
 assert modular(F,9).subs({'h':0,'c':0,'d':0,'l':0})==9*V
 assert modular(F,9)==X*C*D+8*C**3*D+C*Z+9*D**3+D*L+9*V
 # J at weight 7: exact t^0 compatibility
 Q[19]=h*t**7
 W,H,F,R,sol=solve(Q,9)
 assert not cut(H-8*F,9)
 for w,alpha in [(5*I/64,1),(-7*I/64,7)]:
  v1=wt(result(R,1,w),7)
  v2=wt(result(R,2,w)+alpha*F/32,9)
  assert (v1==-h/64 if alpha==1 else v1==7*h/32)
  assert v2==-2*c*v1/7
 # At weight 3 J is independent. z here is the eleventh coefficient.
 Q=[I,o,o,o,I,o,c*t**2]+[d*h**(i-7)*t**(i-4)for i in range(7,19)]+[v*t**3]+[o]*12
 W,H,F,R,sol=solve(Q,9)
 assert modular(F,5)==8*C*V
 assert modular(W,5)==-D*(C+X**2)+C*V
 assert modular(F,9).subs({'v':0}).compose(X,-X**2,D,Z,L,V,L)==9*D**3
 def sub(f):
  return f.subs({'v':0}).compose(X,-X**2,D,Z,L,V,L)
 assert [sub(modular(q,6))for q in R[0]]==[12*D*D,11*D*D,10*D*D]
 assert all(not sub(modular(result(R,0,j),6))for j in [7,8])
 assert sub(modular(result(R,0,10),6))==2*D*D
 g=modular(F,9).subs({'h':0,'c':0})
 assert g==9*D**3+8*D*V**2+7*V**3
 assert modular(result(R,0,10),6).subs({'h':0})==2*D**2+11*D*V+10*V**2
 assert [modular(q,3) for q in R[1]]==[9*V,11*V,12*V]
 r=modular(result(R,2,10)-6*F/8,9).subs({'h':0,'c':0})
 assert r==8*D**3+8*D*V**2+5*V**3
 x=nmod_poly([0,1],13)
 assert (2*x*x+11*x+10).gcd(8*x**3+8*x+5)==x**0
 print("First layer and exact cancellations OK")
if __name__=='__main__':
 test()
