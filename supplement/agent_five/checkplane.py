"""Second check using integer chain arithmetic at (W1,W2,H4)=(1,1,1)."""
from pathlib import Path
import sys
from math import comb
from flint import nmod_mat,nmod_poly,ctx
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
here=Path(__file__).resolve().parent
def read(path,chain):
 cuts={};rel={}
 with (here/path).open()as f:
  for _ in range(23 if chain else 29):
   i,j,k,*tail=map(int,next(f).split())
   key=i,j,k
   h=tail[0]if chain else 0
   cuts[key]=h
   mp={(h,key):1}
   for _ in range(int(next(f))):
    z,a,b,c,d,e,u,x=map(int,next(f).split())
    m=z,(c,e,u)
    mp[m]=mp.get(m,0)-x
   rel[key]={m:x%13 for m,x in mp.items()if x%13}
   for _ in range(7):
    for __ in range(int(next(f))):next(f)
  assert not f.read()
 return cuts,rel
def check():
 cuts,chain=read('z401.cert',True)
 _,border=read('border23.cert',False)
 ids=[(t,m)for m,n in cuts.items()for t in range(n)]
 wt=[t+3*i+5*j+6*k for t,(i,j,k) in ids]
 def shift(v):
  out={}
  for (t,m),x in v.items():
   if t+1<cuts[m]:out[t+1,m]=out.get((t+1,m),0)+x
   else:
    for key,r in chain[m].items():out[key]=out.get(key,0)+x*r
  return {m:x%13 for m,x in out.items()if x%13}
 def row(v):return [v.get(k,0)for k in ids]
 def one(i):return {ids[i]:1}
 ops={1:nmod_mat([row(shift(one(i)))for i in range(401)],13)}
 for j,g in enumerate((3,5,6)):
  cols=[]
  for m,n in cuts.items():
   x=tuple(v+(i==j)for i,v in enumerate(m))
   if x in cuts:v={(0,x):1}
   else:
    rel=border[x]
    v={}
    for t in range(max(h[0]for h in rel),-1,-1):
     v=shift(v)
     for key in cuts:
      if (t,key)in rel:v[0,key]=(v.get((0,key),0)+rel[t,key])%13
   for i in range(n):
    cols.append(row(v))
    if i+1<n:v=shift(v)
  ops[g]=nmod_mat(cols,13)
 w=[];L=[]
 with (here/'plane401.cert').open()as f:
  for line in f:
   n,i,j,k=map(int,line.split())
   if j<0:
    assert j==-1 and n==w[k]+i
    v=L[k]*ops[i]
   else:
    assert n==wt[k]+i+j
    e=nmod_mat([row(one(k))],13)
    v=(e*ops[j])*ops[i]-(e*ops[i])*ops[j]
   L.append(v);w.append(n)
 D=nmod_mat([x.tolist()[0]for x in L],13).det()
 assert int(D)==10 and sum(w)-sum(wt)==8752
 print('rotation check',D,sum(w)-sum(wt))
def boundaries():
 z=nmod_poly([0,1],13)
 a=b=z**0
 A=a*7+9*z
 B=(b-(a*7)**2)*7+9*z*A-36*z**2
 D=z*z+z*A+B
 F=sum((comb(11,i)*(-z)**i*sum((comb(7,j)*comb(7-j,k)*A**j*B**k
  for j in range(8)for k in range(8-j)if j+2*k==9-i),z*0)
  for i in range(10)),z*0)*(-2)
 assert F.degree()==9 and F[9]==5 and F[0]==1
 assert D.degree()==2 and F.gcd(z*D)==1
 print('F_9',F,'z*D',z*D,'gcd',F.gcd(z*D))
 n=8752-468-168-8-3
 assert n==8105
 print('open <=',n,'and after parity <=',n-1)
if __name__=='__main__':
 if sys.platform=='win32':
  import ctypes
  ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
 check();boundaries()

