"""A: merged v=0, N a cubic square. Orders 12,14."""
import os,ctypes
from flint import nmod_poly,ctx
from math import comb
ctx.threads=1
if not __debug__:raise RuntimeError()
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
t=nmod_poly([0,1],13);I=t**0;o=t*0
def conv(A,B,k):
 return sum((A[i]*B[k-i]for i in range(max(0,k+1-len(B)),min(len(A),k+1))),o)
def prod(A,B,n=None):return [conv(A,B,k)for k in range(len(A)+len(B)-1 if n is None else n+1)]
def pwr(A,k):
 r=[I]
 for j in range(k):r=prod(r,A)
 return r
def lin(*args):return [sum((v*f for v,f in zip(args[::2],r)),o)for r in zip(*args[1::2])]
def dot(a,b):return sum((i*j for i,j in zip(a,b)),o)
def cross(x,y):return [x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3]for i in range(3)]
def root(A,n):
 y=[I]
 for i in range(1,n+1):y.append(((A[i]if i<len(A)else o)-conv(y,y,i))/2)
 return y
def quot(B,G):
 L=[]
 for i in range(4):L.append(G[12-i]-conv(L,B,i))
 E=[G[8-i]-conv(L,B,i+4)for i in range(6)]
 return [L[1]-B[1]*L[0]/2,E[1]-E[0]*B[1]],L,proj(B,E)
def proj(B,E):
 u=[g-E[0]*b for g,b in zip(E,B)]
 return [u[2],u[3],u[5]-B[1]*u[4]/2]
def sq(B,L):return proj(B,prod(L,L,5))
def par(E,Q):return [E[0]*Q[i]-Q[0]*E[i]for i in [1,2]]
def common(F):
 h=o
 for p in F:h=h.gcd(p)
 return h
def paths():
 a=-3*I;b=t
 yield 'l',[ -1-a-b,b,a,I]
 a=t;b=-(a*a+10*a+2)/2
 yield 'q',[-1-a-b,b,a,I]
 yield 'd',prod(pwr([-I,I],2),[t,I])
 yield 'r',prod([-I,I],pwr([t,I],2))
V=[(-1)**(j+1)*I for j in range(13)]
def vals(D):
 c,b,a,_=D
 B=root(D[::-1],8)
 J=[conv(B,B,i)for i in range(9,14)]
 assert not J[0]
 j=[J[1],J[2],J[4]-B[1]*J[3]/2]
 N=prod(D,D)
 E=proj(B,[o,o]+N[::-1])
 P=pwr(D,24)[:13]
 W=[I*(pow(i//2,-1,13)if i and not i%2 else 0)for i in range(13)]
 K=prod(W,N,12)
 return B,j,N,E,[P,K,V]
def trim(x,g):
 while x and x.gcd(g)!=1:x=x//x.gcd(g)
 return x
def inspect():
 for label,D in paths():
  B,j,N,E,colors=vals(D)
  rows=[]
  for col in colors:
   h,L,_=quot(B,col)
   rows.append(h)
  u=cross(*zip(*rows))
  G=lin(u[0],colors[0],u[1],colors[1],u[2],colors[2])
  h,L,_=quot(B,G)
  assert h==[o,o]
  print(label,'D0',D[0].factor(),'j',common(par(E,j)).factor(),'rank',common(u).factor())
  print('gcd',common(par(E,sq(B,L))).factor(),'after',trim(common(par(E,sq(B,L))),D[0]).factor())
if __name__=='__main__':inspect()

def nonzero(N):
 a,b,c=N[2],N[1],N[0]
 return a**3+2*a*b+7*c
def obs(D):
 c,b,a,_=D
 B=root(D[::-1],8)
 F=conv(B,B,9)
 N=prod(D,D)
 E=proj(B,[o,o]+N[::-1])
 A=pwr(D,24)[:13]
 W=[I*(pow(i//2,-1,13)if i and not i%2 else 0)for i in range(13)]
 K=prod(W,N,12)
 co=[A,K,V]
 rows=[quot(B,col)[0]for col in co]
 v=cross(*zip(*rows))
 G=lin(v[0],co[0],v[1],co[1],v[2],co[2]);L=quot(B,G)[1]
 return [F,*par(E,sq(B,L))],v
def deriv():
 from flint import nmod_mpoly_ctx
 global t,I,o,V
 sav=(t,I,o,V)
 t,x=nmod_mpoly_ctx.get(('t','x'),13).gens()
 I=t**0;o=t*0;V=[(-1)**(j+1)*I for j in range(13)]
 def out(a):return nmod_poly([int(a[i,0])for i in range(a.degrees()[0]+1)],13)
 result=[]
 for label,D in list(paths())[:2]:
  J=[]
  for i in range(3):
   h=D[:];h[i]+=x
   F,v=obs(h)
   J.append([out(f.derivative(1).subs({'x':0}))for f in F])
  result.append(J)
 t,I,o,V=sav
 return result
