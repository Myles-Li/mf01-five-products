from finite169_scan import *
from math import comb
from flint import nmod_mpoly_ctx
def universal(a,b,c,u,ys=(14,13,12,11,10)):
 o=0*a;I=o+1
 def poly():return [o]*33
 def add(A,v,k,i):
  for j in range(k+1):A[32-i-2*j]+=v*comb(k,j)*(-1)**(k-j)
 P=poly(); D=[]
 for i in ys:
  col=poly();add(col,I,i,1);D.append(col)
 D13=poly(); D13[19]=I
 D13N=poly()
 for i,x in enumerate((I,a,b,c)):
  add(P,x,13,6-2*i);add(D13N,x,0,19-2*i)
 D.extend([D13,D13N])
 G,L,J,E,Q=forms(P[:32])
 B=root(root(P[:32],16),8)
 assert not any(G.values())
 rows=[]
 for C in D:
  X=[x+u*y for x,y in zip(P[:32],C[:32])]
  g,l,j,e,q=forms(X)
  v=root(root(X,16),8)
  out=[g[i]for i in (9,17,19,21,25)]+[l[3],j[1],j[2],e[1],e[2],q[1],q[2],v[3],v[5]]
  rows.append([f.derivative(3).subs({'s':0}) for f in out])
 return [J[0],E[0],Q[0],L[0],L[2],B[2]],[list(r)for r in zip(*rows)]
def get(tag):
 T=nmod_mpoly_ctx.get(('a','b','c','s'),13);t,w,v,u=T.gens()
 a,b,c={'A':(0*t-3,t+3,-t-1),'B':(3*t,3*t*t,t**3),'C':(2*t-1,t*t-2*t,-t*t),'D':(t-2,1-2*t,t)}[tag]
 return (t,w,v),universal(a,b,c,u)
if __name__=='__main__':
 (t,w,v),((j,e,q,r,l,c),R)=get('D')
 H=R[:5]
 W1=H+[R[5]]
 W2=H+[[e*x-j*y for x,y in zip(R[k],R[k+2])]for k in (6,7)]
 for name,T in [('small',W1),('other',W2)]:
  print(name)
  for S in ([0,1,5],[0,1,5,2],[0,1,5,6],[0,1,5,2,6],[0,1,5,2,3],[0,1,5,2,3,6],[0,1,5,2,3,4],[0,1,5,2,3,4,6]):
   print(S,rankgcd(T,S))
