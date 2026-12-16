"""Independent check of the tail from univariate coordinate identities.
Assumes these identities checked separately. Y=T-1 for k=1,2 and Y=T-6 for k=3.
"""
from flint import nmod_poly,ctx
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('keep assertions')
ctx.threads=1
X=nmod_poly([0,1],13);O=0*X;I=X**0
def data(path):
 raw=Path(path).read_bytes()
 assert raw and not len(raw)%12 and max(raw)<13
 n=len(raw)//12
 d0,d,*l=[nmod_poly(list(raw[i:i+n]),13) for i in range(0,len(raw),n)]
 assert d0 and d and not d%d0
 return d0,d,l[:5],l[5:]
def away(f,v):
 while f.degree()>0:
  a=f.gcd(v)
  if a.degree()==0:break
  f=f//a
 return f
def polynomial_check(k,Y,m,coords,verbose=False):
 def log(*args):
  if verbose:print(*args,flush=True)
 if m.degree()<=0:return I
 z,c,d,e,g=[t%m for t in coords]
 assert k in (1,2,3)
 a=I+(1 if k==3 else 2)*z
 b=((6+Y) if k==3 else (I+Y+3*z*z))%m
 Q=[I,a,b,c,d,e]
 def prod(A,B,l):
  C=[O for _ in range(l+1)]
  for i,x in enumerate(A[:l+1]):
   if x:
    for j,y in enumerate(B[:l-i+1]):
     if y:C[i+j]=C[i+j]+x*y
  return [v%m for v in C]
 def power(A,u,l):
  V=[I]
  for bit in bin(u)[2:]:
   V=prod(V,V,l)
   if bit=='1':V=prod(V,A,l)
  return V
 def inv_series(U,l):
  V=[I]
  assert U[0]==I
  for i in range(1,l+1):
   V.append(-sum((U[j]*V[i-j] for j in range(1,min(i+1,len(U)))),O)%m)
  return V
 w=prod(power([I,-z],k+1,k+1),Q,6+k)
 w[6]=(w[6]+g)%m
 qz=O
 for h in Q:qz=(qz*z+h)%m
 ok=m
 for u in (z,g,e,qz):ok=away(ok,u)
 log("regular degree",ok.degree())
 if ok.degree()==0:return I
 v=pow(z,13,m);gamma=g*v%m
 P=w+[O]*(13-len(w))+[-v*f%m for f in w]+[O]*(20-len(w))
 P[19]=(P[19]-gamma)%m
 U=power(w,7,18)
 D=((pow(w[1],13,m)+v)*7)%m
 S=U[:13]+[(U[i]-D*U[i-13])%m for i in range(13,17)]
 C=power(w,10,9)
 B=C[:9]
 G=[(u-t)%m for u,t in zip(prod(S,S,29),P)]
 J=[(u-t)%m for u,t in zip(prod(B,B,13),S)]
 assert not any(G[:17]+J[:9]) and not (J[9]+2*C[9])%m
 assert not (G[17]+2*(U[17]-D*U[4]))%m
 div=prod(G[20:],inv_series(B,5),5)
 L=div[:4];h=(7*B[1])%m
 high=[C[9],G[17],G[18],G[19],(L[1]-h*L[0])%m,div[5]]
 for a0 in high:ok=ok.gcd(a0)
 log("high degree",ok.degree())
 if ok.degree()==0:return I
 def proj(X0):
  def f(i):return (X0[i]-B[i]*X0[0])%m
  return [f(2),f(3),(f(5)-h*f(4))%m]
 E=[(u-t)%m for u,t in zip(G[20:],prod(B,L,9))]
 j,t,q=proj(J[8:]),proj(E[4:]),proj(prod(L,L,5))
 pair=lambda u,v:[(u[i-2]*v[i-1]-u[i-1]*v[i-2])%m for i in range(3)]
 jt=pair(j,t);tq=pair(t,q);jq=pair(j,q)
 det=sum((u*v for u,v in zip(jt,q)),O)%m
 ok=ok.gcd(det)
 log("determinant degree",ok.degree())
 if ok.degree()>0:
  for x,y,z0 in zip(jt,tq,jq):ok=ok.gcd(z0*z0-4*x*y)
 log("remaining degree",ok.degree())
 return ok
def check(k,path):
 d0,d,H,C=data(path)
 m=d0
 for h in H:m=away(m,h)
 exc=d0//m
 # If H vanishes at a point C must vanish there as well.
 for h,c in zip(H,C):
  zero=exc//away(exc,h)
  if not zero.degree():continue
  impossible=away(zero,c)
  exc=exc//impossible
 print("degree d0,d,regular,possible exceptional",d0.degree(),d.degree(),m.degree(),exc.degree(),flush=True)
 if m.degree()==0:return exc
 coords=[]
 for h,c in zip(H,C):
  f,b,_=h.xgcd(m);assert f==I
  t=b*c%m
  assert not (t*h-c)%m
  coords.append(t)
 r=polynomial_check(k,X,m,coords,True)
 out=r*exc
 if out.degree()<=50:print('remaining',out,flush=True)
 else:print('remaining degree',out.degree(),flush=True)
 return out
if __name__=='__main__':
 if len(sys.argv)>1:
  check(int(sys.argv[1]),sys.argv[2])
 else:
  for k,(a,b,c,d,e,g) in [(1,(7,5,2,1,6,2)),(2,(1,10,12,9,7,8))]:
   s=pow(a-2,-1,13)
   pt=[I*(u*s**i%13) for u,i in zip((1,c,d,e,g),(1,3,4,5,6))]
   y=((b-3)*s*s-1)%13
   m=(X-y)**3
   assert polynomial_check(k,X,m,pt,True).degree()==0

