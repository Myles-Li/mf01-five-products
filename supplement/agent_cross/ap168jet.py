"""Jet tests at the aligned AP chamber."""
import os,ctypes,sys
from pathlib import Path
from flint import nmod_mpoly_ctx,ctx
from math import comb
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from agent_five.ap169low import N
M=nmod_mpoly_ctx.get(('t','u'),13)
t,u=M.gens()
I=t**0;o=t*0
J=[[int(v.p)*pow(int(v.q),-1,13)%13 for v in row]for row in N.tolist()]
indices=[2,3,5,9,13]
def short(y):return y%t**14%u**7
def prod(A,B,k):return short(sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),o))
def root(A,n):
 X=[I]
 for i in range(1,n+1):X.append(short((A[i]-prod(X,X,i))/2))
 return X
def coeff(x,j):return M.from_dict({(0,k):v for (m,k),v in x.to_dict().items()if m==j})
def D(i):
 if i%2==0:return 0
 return 25*(-1)**((i-7)//2)*comb(12,(i-7)//2)*pow(32-i,-1,13)%13
def forms(P0,H):
 P=P0[:]
 for i in range(7):P[13+i]=short(P[13+i]+H*P[i])
 S=root(P,16);B=root(S,8)
 A=[prod(B,B,k)-S[k]for k in range(9,14)]
 G=[prod(S,S,k)-P[k]for k in range(30)]
 L=[]
 for i in range(4):L.append(G[20+i]-prod(B,L,i))
 E=[G[24+i]-prod(B,L,4+i)for i in range(6)]
 R=[[A[1+i],short(E[2+i]-E[0]*B[2+i]),short(prod(L,L,2+i)-L[0]**2*B[2+i])]for i in [0,1,3]]
 return [G[18],G[19],A[0],G[17],L[1],E[1]],R
def solve(s):
 d=g=o
 c=-1+2*t**4+s
 for it in range(18):
  P=[I,o,o,o,I,o,c*t*t]+[short((u*(-1)**(i-7)+d*D(i))*t**(i-4))for i in range(7,19)]+[short(g*t**7)]+[o]*13
  h=o;P9=P[9];P[9]=o
  for m in range(1,14):
   f=[coeff(q,m)for q in forms(P,h)[0][:5]]
   v=[-sum(J[i][j]*f[j]for j in range(5))*t**m for i in range(5)]
   h+=v[-1]
   for i in range(4):P[indices[i]]+=v[i]
  F,R=forms(P,h);assert not any(F[:5])
  W=P[9]-P9
  assert not W%t**5 and not F[-1]%t**9
  if not W and not F[-1]:break
  d=short(d-(W//t**5)/5)
  g=short(g-(F[-1]//t**9)/5)
 assert not W and not F[-1]
 return d,g,h//t**13,R,c

def test():
 vrow=[1,2,3]
 def ud(C,i):return int(C.to_dict().get((0,i),0))
 def check(q):return [[ud(coeff(f,j),2)for f in row]for j,row in zip((6,7,9),q)]
 def projected(R,c,w):
  w0=w+w*t**4
  def row(R0):return short(4*w0**2*R0[0]-4*w0*R0[1]+R0[2])
  h,k,m=map(row,R)
  return coeff(h,10)%u**4,coeff(m+2*c*k*t*t/7,13)%u**4
 d,g,b,R,c=solve(o)
 assert [f%t%u**4 for f in (d,g,b)]==[o,6*u**3,11*u**3]
 y=check(R)
 assert y==[[f*k%13 for k in vrow]for f in (12,2,9)]
 d,g,b,R,c=solve(u)
 assert [ud(f,2) for f in (d,g,b)]==[8,10,6]
 assert [[(a-b)%13 for a,b in zip(X,Y)]for X,Y in zip(check(R),y)]==[[2,4,6],[0,8,6],[8,9,9]]
 d,g,b,R,c=solve(2*u*u)
 assert [f%t%u**4 for f in (d,g,b)]==[3*u**3,o,10*u**3]
 assert projected(R,c,8)==(12*u**3,o)
 assert projected(R,c,7)==(11*u**3,8*u**3)
 print('quadratic r, cubic r, r s, and the two projected rows OK')
 from flint import nmod_poly as Poly
 w=t
 v=4*w*w+5*w+3
 P=7*w+6+2*u*v
 Q=6*w*w+3*w+9+9*u*v
 assert P.resultant(Q,0)==12*(u-5)**2
 w=Poly([0,1],13)
 v=4*w*w+5*w+3
 A=7*w+6
 B=6*w*w+3*w+9
 assert v.gcd(A)==1
 assert (-9*v+A).gcd(5*v+B)==1
 assert [int(v(j))for j in (8,7)]==[0,0]
 print('common-root checks at the second and fourth layers OK')
if __name__=='__main__':test()
