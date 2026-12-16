"""Use only the polynomial certificate checked by all169.cpp, not the discovery series."""
from solve169 import load,remove,base,poly,I,O,X,w,sys,perf_counter
def conclusion():
 d0,d,*z=load('final169.coeff')
 H,C=z[:5],z[5:]
 assert len(H)==len(C)==5 and d0 and d
 m=d0
 for h in H:m=remove(m,h)
 exc=d0//m
 print('degrees D0,D,m,H,exc',d0.degree(),d.degree(),m.degree(),[h.degree() for h in H],exc.degree(),flush=True)
 print('exception T roots',[(int(y+6),i)for y,i in exc.roots()],flush=True)
 if exc.degree()>0 and exc.degree()<600:print('exception factors',exc.factor()[1],flush=True)
 c,d,e,f,v=[h.xgcd(m)[1]*r%m for h,r in zip(H,C)]
 print('v common degree',m.gcd(v).degree(),flush=True)
 r=remove(m,v)
 print('after removing v zeros',r.degree(),flush=True)
 if r.degree()<=0:return
 def mul(a,b,n):
  z=[O]*(n+1)
  for i,x in enumerate(a[:n+1]):
   for j,y in enumerate(b[:n+1-i]):z[i+j]+=x*y
  return [t%r for t in z]
 def root(P,n):
  z=[I]
  for k in range(1,n+1):z.append((P[k]-sum((z[i]*z[k-i] for i in range(1,k)),O))*7%r)
  return z
 c,d,e,f,v=[k%r for k in (c,d,e,f,v)]
 P=[I,I,X+6,c,d,e,f,v]+[O]*24
 S=root(P,16);B=root(S,8)
 G=mul(S,S,29);J=mul(B,B,13)
 J=[(p-s)%r for p,s in zip(J,S)]
 assert not any((x-y)%r for x,y in zip(G[:17],P))
 L=[]
 for i in range(4):L.append((G[i+20]-sum((L[j]*B[i-j] for j in range(i)),O))%r)
 E=[(G[i+20]-x)%r for i,x in enumerate(mul(B,L,9))]
 h=B[1]*7%r
 N=r
 for y in [J[9],G[17],G[18],L[1]-h*L[0],E[5]-B[1]*E[4]]:N=N.gcd(y)
 print('after high five',N.degree(),flush=True)
 def projection(a):
  b=[(x-a[0]*y)%N for x,y in zip(a,B)]
  return b[2],b[3],(b[5]-h*b[4])%N
 j=(J[10]%N,J[11]%N,(J[13]-h*J[12])%N)
 e=projection(E[4:]);q=projection(mul(L,L,5))
 D=sum(((j[i]*e[(i+1)%3]-j[(i+1)%3]*e[i])*q[(i+2)%3] for i in range(3)),O)
 N=N.gcd(D)
 print('after determinant',N.degree(),flush=True)
 for i,k in ((0,1),(0,2),(1,2)):
  def minor(u,y):return (u[i]*y[k]-u[k]*y[i])%N
  R=minor(j,q)**2-4*minor(j,e)*minor(e,q)
  N=N.gcd(R)
  print('after pair',i+1,k+1,N.degree(),flush=True)
  if N.degree()<=0:break
 if N.degree()>0 and N.degree()<800:print(N.factor()[1],flush=True)
if __name__=='__main__':
 conclusion()
