"""Against finite168h.py reconstruct all 25 rows with direct formal division.
The first two root powers are evaluated by ordinary binomial coefficients.
"""
from fractions import Fraction
from flint import nmod_mpoly_ctx,ctx
from finite168h import setup_h,wt,w
if not __debug__:raise RuntimeError()
ctx.threads=1

def audit(payload='agent_cross/hchart.txt'):
 R,source,dir0=setup_h()
 a,b,c,d,f,h,v,u=R.gens()
 z=a*0;e=a**0
 def mul(A,B,i):
  return sum((x*B[i-k] for k,x in enumerate(A)if 0<=i-k<len(B)),z)
 def prod(A,B,n):
  return [mul(A,B,i)for i in range(n+1)]
 def derv(A):return [i*A[i] for i in range(len(A))]
 def root(A,r,n):
  Y=[e]+[z]*n;V=Y[:]
  B=[z]+A[1:]
  q=Fraction(1)
  for i in range(1,n+1):
   q=q*(Fraction(1,r)+1-i)/i
   assert q.denominator%13
   V=prod(V,B,n)
   Y=[x+(q.numerator*pow(q.denominator,-1,13)%13)*y for x,y in zip(Y,V)]
  return Y
 h0=[e,a,b,c,d,f,h]
 W=prod(h0,h0,6)+[v]
 P=prod(W,[e]+[z]*12+[-u],32)
 H=root(P,2,16);B=root(P,4,8)
 assert H[:7]==h0 and prod(B,B,8)==H[:9]
 G=[mul(H,H,i)-P[i]for i in range(33)]
 J=[mul(B,B,i)-H[i]for i in range(14)]
 beta=B[1]/2
 j=[J[10],J[11],J[13]-beta*J[12]]
 def vec3(X):return [X[2],X[3],X[5]-beta*X[4]]
 def red(X):return vec3([X[i]-X[0]*B[i]for i in range(6)])
 def count(Y,i):
  return 7*mul(W,Y,i)-mul(W,derv(Y),i)+mul(derv(W),Y,i)
 def model(R0):
  p,s,r=R0
  Y=[z,p,3*beta*p,s,r]
  L=[]
  for i in range(4):
   L.append(Y[i+1]-mul(B,L,i))
  assert L[1]==beta*p
  C=[z]
  for i in range(1,5):C.append(count(Y,i)-mul(H,C,i))
  Y.append((mul(H,C,5)-count(Y,5))/2)
  E=Y[5]-mul(B,L,4)
  Y.append(mul(B,L,5)+E*B[1]);Y.append(z)
  F=C[:]
  for i in range(5,8):F.append(count(Y,i)-mul(H,F,i))
  assert not F[5]
  for i in range(8,15):
   Y.append((mul(H,C,i)-count(Y,i))/(7-i))
   assert count(Y,i)==mul(H,C,i)
  rho=-Y[14]
  rows=F[6:8]+[count(Y,i)-mul(H,C,i)for i in range(15,21)]
  # Now v*Q is an honest polynomial in x.  The free seventh term is rho/v.
  V=[v*y+(rho*W[i-7]if i>=7 else z)for i,y in enumerate(Y)]
  assert not V[14] and V[7]==rho
  rows+=[C[4]*H[16]-V[13],2*C[4]*H[15]-V[12]]
  vv=[V[k+1]-v*mul(B,L,k)for k in range(13)]
  ee=red(vv[4:10]);q=red(prod(L,L,5))
  return rows,Y[:14],C,ee,q
 M=list(zip(*(model([e if i==k else z for k in range(3)])[0]for i in range(3))))
 def cross(x,y):
  return [x[(i+1)%3]*y[(i-1)%3]-y[(i+1)%3]*x[(i-1)%3]for i in range(3)]
 def det(x,y):return x[0]*y[1]-x[1]*y[0]
 def dot(x,y):return sum((s*t for s,t in zip(x,y)),z)
 nom=[G[k]for k in (20,22,23)]
 t=cross(M[0],M[1]);assert t==dir0
 row,Y,C,ee,q=model(nom)
 expected=[J[9],G[17],G[18],G[19],G[21]-3*beta*G[20],
           G[24]-Y[5],G[25]-Y[6],v*H[16]-C[4]]
 # Rebuild the missing order seven via the y^14 differential coefficient.
 psi=(count(Y,14)-mul(H,C,14))/(7-14)
 expected+=[v*G[26]-psi]+row[:2]+cross(t,nom)
 for r in M[2:]:
  f=dot(r,t)
  if not f:continue
  for x in (u,v,a):
   while not f%x:f=f//x
  expected.append(f)
 _,_,_,ee,q=model(t)
 def modV(X):return [X[1]-W[1]*X[0],X[2]-(W[3]-beta*W[2])*X[0]]
 h1,h2,h3=map(modV,(j,ee,q))
 g=det(h1,h3)**2
 F=v*v*g-4*det(h1,h2)*det(h2,h3)
 assert not F%v**2
 expected+=[dot(q,cross(j,ee)),F//v**2]
 assert len(source)==len(expected)==24
 for i,(x,y)in enumerate(zip(source,expected)):assert x==y,i
 expected+=[sum((val**13*u**(7-i)for i,val in enumerate(W)),z),G[20]]
 with open(payload,encoding='ascii')as stream:
  assert int(stream.readline())==25
  for ref in expected:
   n,m=map(int,stream.readline().split());assert n==wt(ref)
   d={}
   for _ in range(m):
    *E,k,r=map(int,stream.readline().split())
    aa=n-sum(x*y for x,y in zip(E,w[2:]))-2*k
    assert aa>=0
    idx=(aa,k,*E)
    assert idx not in d
    d[idx]=r
   assert ref==R.from_dict(d)
  assert not stream.read()
 print('all 25 equations and exact G20, binomial roots and full y^14 recursion PASS')
if __name__=='__main__':audit()

def replay():
 import subprocess
 from pathlib import Path
 cmd=['agent_cross/finite168h.exe','agent_cross/hchart.txt','47','43','98','6']
 p=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,check=True,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
 assert p.stdout.strip().endswith('certified G20^2 v^4 u^2 = 0')
 Path('agent_cross/finite168h.log').write_text(' '.join(cmd)+'\n'+p.stdout,encoding='utf-8')
 print('\n'.join(p.stdout.strip().splitlines()[-5:]))
if __name__=='__main__':replay()
