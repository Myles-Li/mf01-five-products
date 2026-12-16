"""Audit the exact 13-adic Hermite basis and cached homogeneous inputs from scratch.
Run from MF-01 with tmp/deps on PYTHONPATH.  This does not assert .rel membership.
"""
import os,ctypes
from pathlib import Path
from math import comb
from flint import ctx,nmod_mpoly_ctx,fmpq_poly,fmpq
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__: raise RuntimeError('assertions required')
x=fmpq_poly([0,1])
def red(q):
 assert int(q.q)%13
 return int(q.p)*pow(int(q.q),-1,13)%13
def basis(a):
 # Restore the low terms by inverting x^a at x=1 in the local y=x-1 coordinates.
 b=27-a
 def inv(p):
  return sum(((-1)**j)*comb(a+j-1,j)*(x-1)**j for j in range(b))*p
 H=x**a*inv(1)
 assert H(0)==0 and H(1)==1 and H.degree()==26
 assert red(1/H[26])==12
 P=[]
 for i in range(7):
  top=x**(26+i)
  raw=top-x**a*sum(comb(26+i-a,j)*(x-1)**j for j in range(b))
  f=raw-H*(raw[26]-(1 if i==0 else 0))/H[26]
  assert f.degree()==26+i and f[26+i]==1 and all(f[j]==0 for j in range(26,26+i))
  assert not (f%x**a) and not (f-f(1))%((x-1)**b)
  assert all(red(f[j])>=0 for j in range(33))
  P.append(f)
 G=((2**26)*P[0]((x+1)/2)-(x*x-1)**13)*fmpq(-1,2)
 assert all(red(c)==0 for c in (G-x**13-1).coeffs())
 assert not ((G-G(1)-(x*x-1)**13/2)%(x-1)**b)
 assert not ((G-G(-1))%(x+1)**a)
 print('integral 7-by-33 basis',a, 'H0 mod 13 ok')
 return P
def mul(P,Q):
 r=[P[0]*0]*(len(P)+len(Q)-1)
 for j,u in enumerate(P):
  if u:
   for i,v in enumerate(Q):
    if v:r[j+i]+=u*v
 return r
def sqrt(f):
 # Successively remove the whole principal term of the current error.
 d=len(f)//2
 s=[f[0]*0]*d+[f[-1]]
 err=f[:];err[-1]*=0
 for j in range(d-1,-1,-1):
  s[j]=err[d+j]/2
  if s[j]:
   for k in range(j+1,d):
    err[k+j]-=2*s[k]*s[j]
   err[2*j]-=s[j]*s[j]
 return s
def sub(P,Q):return [u-v for u,v in zip(P,Q)]
def equations(P):
 S=sqrt(P);B=sqrt(S)
 G=sub(mul(S,S),P);J=sub(mul(B,B),S)
 assert not any(G[16:]) and not any(J[8:])
 # Remove the three forbidden coefficients before monic polynomial division.
 rem=G[:13]; q=[B[0]*0]*5
 for j in range(4,-1,-1):
  q[j]=rem[8+j]
  for k,v in enumerate(B):rem[j+k]-=v*q[j]
 return [J[7],G[15],G[14],G[13],q[3]-B[7]*q[4]/2,rem[7]],q
def compare(tag,w,eqs,seed):
 p=Path('tmp')/tag
 def terms(g):return {m:int(k) for m,k in g.to_dict().items()}
 def one(f,d,m,has_first):
  t={}
  for _ in range(m):
   *v,c=map(int,next(f).split())
   if not has_first:
    v.insert(0,(d-sum(a*b for a,b in zip(v,w[1:])))//w[0])
   j=tuple(v)
   assert len(v)==len(w) and min(v)>=0 and 0<c<13 and j not in t
   assert sum(i*k for i,k in zip(v,w))==d
   t[j]=c
  return t
 with p.with_suffix('.polys').open() as f:
  assert list(map(int,next(f).split()))==[13,len(eqs)]
  for g in eqs:
   d,m=map(int,next(f).split())
   assert one(f,d,m,False)==terms(g),(tag,d)
  assert not f.read().strip()
 with p.with_suffix('.seed').open() as f:
  ch,d,m=map(int,next(f).split())
  assert ch==13 and one(f,d,m,True)==terms(seed) and not f.read().strip()
 print(tag,'all high coefficients and seed agree')
def finite(k):
 z,a,b,c,d,e=nmod_mpoly_ctx.get(tuple('zabcde'),13).gens()
 O=z*0; I=O+1
 def full(n,Q):
  return [O]*(13-k)+mul([comb(n,j)*(-z)**(n-j)for j in range(n+1)],Q)
 P=full(14+k,[e,d,c,b,a,I])
 F,q=equations(P)
 w=(1,1,2,3,4,5)
 compare('equalpole'+str(k),w,F,z**8*e*q[4])
 compare('equal2pole'+str(k),w,F+[q[4]],z**6*e*q[2])
 P=full(15+k,[d,c,b,a,I])
 P[13]-=2*z**13*e;P[26]+=e
 F,_=equations(P)
 compare('overpole'+str(k),(1,1,2,3,4,6),F,z**11*d*e**3)
def quartic(a,C):
 z,u,v,w,d=nmod_mpoly_ctx.get(tuple('zuvwd'),13).gens()
 O=z*0; I=O+1
 M=[d,w,v,u,I]
 P=[sum((h*z**(26+i-j)*red(C[i][j]) for i,h in enumerate(M)if 26+i>=j),O) for j in range(31)]
 diff=sum((h*z**i*red(C[i](1)) for i,h in enumerate(M)),O)
 def rows(P):
  s=sqrt(P); return sub(mul(s,s),P)[14:8:-1]
 compare('quart27end'+str(a),(1,1,2,3,4),rows(P),z**(30 if a==11 else 29)*diff**3)
 z,u,v,w=nmod_mpoly_ctx.get(tuple('zuvw'),13).gens()
 n=27-a
 Q=[w,v,u,z**0]
 P=[z*0]*a+mul([comb(n,j)*(-z)**(n-j)for j in range(n+1)],Q)
 sig=z*(1-a%2)
 E=sum(c*sig**j for j,c in enumerate(Q))
 compare('quart27cub'+str(a),(1,1,2,3),rows(P),z**16*E**13*w**6)
def frobenius():
 a,b,c,d,e,f=nmod_mpoly_ctx.get(tuple('abcdef'),13).gens()
 o=0*a
 F,_=equations([o]*26+[f,e,d,c,b,a,a**0])
 compare('gamma3',(1,2,3,4,5,6),F[:3]+F[4:],F[3]**3)
 u=a
 F,_=equations(mul([o]*13+[-2*u]+[o]*12+[a**0],[f,e,d,c,b,o,a**0]))
 # The variable u is last on disk. Swap cyclically in all high equations.
 F=[h.compose(f,a,b,c,d,e) for h in F]
 compare('depr3',(2,3,4,5,6,13),F[:3]+F[4:],F[3]**3)
if __name__=='__main__':
 for a in [10,11,12]:
  C=basis(a);quartic(a,C);finite(13-a)
 frobenius()
