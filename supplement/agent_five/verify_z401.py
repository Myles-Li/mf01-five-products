"""Independent check of all 23 z-chain identities for (10,17).
Only Python, python-flint and z401.cert are needed.
"""
from flint import nmod_mpoly_ctx,ctx
from math import comb
from pathlib import Path
from hashlib import sha256
import sys
if not __debug__:raise RuntimeError('enable assertions')
ctx.threads=1
here=Path(__file__).resolve().parent
R=nmod_mpoly_ctx.get(('z','a','b','c','d','e','u'),13)
z,a,b,c,d,e,u=R.gens()
wt=(1,1,2,3,4,5,6)
nil=0*z;one=1+nil
def mul(x,y,n):
 return [sum((x[i]*y[j-i]for i in range(max(0,j+1-len(y)),min(j+1,len(x)))),nil)for j in range(n+1)]
def power(x,t,n):
 ans=[one]
 for i in range(t):ans=mul(ans,x,n)
 return ans
def equations():
 H1=a/2;H2=(b-H1*H1)/2;H3=(c-2*H1*H2)/2
 w4=2*d+2*H1*H3+H2*H2
 first=[one,a,b,c,w4,e]
 Q=[]
 # Formal triangular solve, rather than negative-binomial expansion.
 Y=[comb(4,i)*(-z)**i for i in range(5)]
 for j,v in enumerate(first):Q.append(v-sum((Q[j-i]*Y[i]for i in range(1,min(j,4)+1)),nil))
 g=u-mul(Q,Y,6)[6]
 P=mul(Q,[comb(17,i)*(-z)**i for i in range(18)],32)
 P[6]+=g;P[19]-=2*g*z**13
 assert P[:7]==first+[u]
 W=P[:10]
 H=power(P,7,16)
 for i in range(13,17):H[i]-=a**13*H[i-13]/2
 C=power(P,10,9)
 G=[x-y for x,y in zip(mul(H,H,29),P)]
 assert H[4]==d and not any(G[:17]) and mul(C,C,8)==H[:9]
 D=mul(G[20:26],power(C,12,5),5)
 # V_i/z^2 generated directly from the differentiated products.
 WH=mul([i*x for i,x in enumerate(W)],H,26)
 HW=mul([i*x for i,x in enumerate(H)],W,26)
 S=[nil]*8
 for i in range(3,8):
  v=WH[i+19]-2*HW[i+19]-2*(3-i)*g*z**13*H[i]
  assert not v%(z*z)
  S[i]=v//(z*z)
 U=power(W,5,7)
 I=[nil,6*one,a]
 def coeff(v):
  w=mul(U,v,7)
  A=mul(W,[w[i]/(7-i)for i in range(7)],6)
  return mul(A,power(C,12,6),6)[6],w[7]
 x,y=coeff(I);s,t=coeff(S)
 P29=x*t-y*s
 return [-2*C[9],G[17],G[18],G[19],D[1]-C[1]*D[0]/2,D[5],P29]
def take(f,n):
 t={}
 for _ in range(int(next(f))):
  *m,v=map(int,next(f).split())
  k=tuple(m)
  assert len(k)==7 and min(k)>=0 and sum(x*y for x,y in zip(k,wt))==n and 0<v<13 and k not in t
  t[k]=v
 return R.from_dict(t)
def verify():
 E=equations()
 file=here/'z401.cert'
 print('SHA256',sha256(file.read_bytes()).hexdigest(),flush=True)
 cuts={};A=[]
 with file.open()as f:
  for _ in range(23):
   i,j,k,r,n=map(int,next(f).split())
   m=i,j,k
   assert m not in cuts and min(m)>=0 and r>0 and n==r+3*i+5*j+6*k
   cuts[m]=r
   v=take(f,n)
   q=[take(f,n-w)for w in (9,17,18,19,21,25,29)]
   assert v==sum((p*x for p,x in zip(q,E)),nil)
   A.append(v-z**r*c**i*e**j*u**k)
  assert not f.read()
 assert len(cuts)==23 and (0,0,0)in cuts and sum(cuts.values())==401
 for h in A:
  for m in h.monoms():assert m[0]<cuts[m[3],m[5],m[6]]
 print('checked',len(cuts),'rows and leading powers',list(cuts.values()))
 print('monic degree',sum(cuts.values()),'matrix terms',sum(map(len,A))+23)
 expected=set(tuple(x+(i==j)for i,x in enumerate(m))for m in cuts for j in range(3))-set(cuts)
 file=here/'border23.cert'
 print('SHA256',sha256(file.read_bytes()).hexdigest(),flush=True)
 assert len(expected)==29
 with file.open()as f:
  for _ in range(29):
   i,j,k,n=map(int,next(f).split())
   expected.remove((i,j,k))
   assert n==3*i+5*j+6*k
   v=take(f,n)
   q=[take(f,n-w)for w in (9,17,18,19,21,25,29)]
   assert v==sum((p*x for p,x in zip(q,E)),nil)
   assert all((m[3],m[5],m[6])in cuts for m in (v-c**i*e**j*u**k).monoms())
  assert not expected and not f.read()
 print('all 29 border identities verified')
if __name__=='__main__':
 if sys.platform=='win32':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 verify()

