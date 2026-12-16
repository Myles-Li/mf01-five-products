"""Dimensions and initial monomials for p=a-2z,q=b-3z^2."""
from pathlib import Path
import ctypes,os,itertools
from flint import nmod_mat,ctx
ctx.threads=1
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
base=Path(__file__).resolve().parent
def read():
 with (base/'high.txt').open() as f:
  top,K,N=map(int,f.readline().split())
  weights=list(map(int,f.readline().split()))
  yield weights
  for i in range(N):
   w,k=map(int,f.readline().split())
   v={}
   for j in range(k):
    r,A,B,D,H,x=map(int,f.readline().split())
    Z=w-weights[r]-4*D-5*H
    m=(r,Z,D,H)
    v[m]=(v.get(m,0)+x*pow(2,A,13)*pow(3,B,13))%13
   yield w,[(m,v[m])for m in v if v[m]]
def mon(w):
 for h in range(w//5,-1,-1):
  for d in range((w-5*h)//4,-1,-1):
   yield (w-4*d-5*h,d,h)
def find(upper=56):
 src=read();weights=next(src);rows=list(src)
 Y=[];Yset=set()
 T=I=J=0
 G=[1]+[0]*upper
 for v in (1,3,4,5,6):
  for i in range(v,upper+1):G[i]+=G[i-v]
 for v in (9,17,18,19,21,25):
  for i in range(upper,v-1,-1):G[i]-=G[i-v]
 
 for t in range(upper+1):
  m=[(i,*x)for i,k in enumerate(weights)for x in mon(t-k)]
  m.sort(key=lambda x:(x[3],x[2],x[1],x[0]),reverse=True)
  r=[(y,j)for j,(w,v)in enumerate(rows)for y in mon(t-w)]
  M=nmod_mat(len(r),len(m),13)
  loc={x:i for i,x in enumerate(m)}
  for i,((a,b,c),j)in enumerate(r):
   for (k,Z,D,H),x in rows[j][1]:M[i,loc[(k,Z+a,D+b,H+c)]]=x
  R,rank=M.rref()
  piv=set()
  for i in range(rank):
   k=next(j for j in range(i,len(m)) if int(R[i,j]))
   piv.add(k)
  y=[x for i,x in enumerate(m) if i not in piv]
  old=len(Yset)
  Y+=y
  Yset.update(y)
  bds=[]
  for k,Z,D,H in m:
   if (k,Z,D,H) in Yset:continue
   l=sum(m0 in Yset for m0 in ((k,Z-1,D,H),(k,Z,D-1,H),(k,Z,D,H-1)))
   if l:bds.append(l)
  borders=len(bds)
  paths=sum(bds)
  rel=len(y)-G[t]
  I+=borders;T+=rel;J+=paths
  if t>=44:print(t,'dims',len(m),len(y),len(Y),'borders',borders,paths,I,J,'rels',rel,T,'last',y[-4:]if len(y)<10 else '')
 print('independent', [sum(m[i]==0 for m in Y)for i in (1,2,3)])
if __name__=='__main__':find()
