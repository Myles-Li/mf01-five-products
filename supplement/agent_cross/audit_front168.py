"""Input and boundary checks for frontplan168 / fronteval168. No source import."""
import os,ctypes,sys
from pathlib import Path
from array import array
from bisect import bisect_left
if os.name=='nt':ctypes.windll.kernel32.SetPriorityClass(ctypes.c_void_p(-1),0x40)
if not __debug__:raise RuntimeError()
root=Path(__file__).resolve().parents[1]/'tmp'/'nonpar'
ws=(3,4,5,6,7,13)
def key(e):return sum(i<<(7*(5-j))for j,i in enumerate(e))
def weight(x):return sum(ws[j]*((x>>(7*(5-j)))&127)for j in range(6))
def polys(name,sym):
 with open(root/name)as f:
  head=f.readline().split()
  count=int(head[-1])
  for _ in range(count):
   d,n=map(int,f.readline().split());p={}
   for _ in range(n):
    e=tuple(map(int,f.readline().split()))
    assert len(e)==7+sym and 0<e[-1]<13 and all(0<=i<100 for i in e[:-1])
    m=key(e[:6]);h=e[6]if sym else 0
    assert weight(m)+2*h<=d and (m,h) not in p
    p[(m,h)]=e[-1]
   yield d,p
  assert not f.read().strip()
def at(p,b):
 q={}
 for (m,h),r in p.items():q[m]=(q.get(m,0)+r*pow(b,h,13))%13
 return {m:r for m,r in q.items()if r}
def sq(p):
 d={}
 for m,a in p.items():
  for n,v in p.items():d[m+n]=(d.get(m+n,0)+a*v)%13
 return {m:v for m,v in d.items()if v}
def check_inputs():
 src=polys('symbol.dat',1)
 fixed=[polys(name,0)for name in ('../fixbmore.in','in2.in','in3.in')]
 rows=[];high=0
 for d,p in src:
  rows.append(d);high=max(high,max(h for m,h in p))
  for b,file in enumerate(fixed,1):
   d2,q=next(file);assert d==d2 and at(p,b)==at(q,0)
 assert all(not list(f)for f in fixed)
 [(d,base)]=list(polys('base.dat',1));assert d==19
 for b,name in enumerate(('test3.in','testb2.in','testb3.in'),1):
  [(D,P)]=list(polys(name,0));assert D==104
  assert {m+(4<<7):v for m,v in sq(sq(at(base,b))).items()}==at(P,0)
 print('specializations and fourth powers passed',rows,'max h',high)
 return rows
def plan(name,rw):
 with open(root/name)as f:
  D,m,n,h=map(int,f.readline().split())
  lo=[tuple(map(int,f.readline().split()))for _ in range(n)]
  hi=[tuple(map(int,f.readline().split()))for _ in range(h)]
  cols=list(map(int,f.readline().split()));assert len(cols)==m
 assert len(set(cols))==m
 w=list(map(weight,cols));assert sorted(w)==w and w[-1]<=D
 assert len({p for d,t,key0,p in lo})==n
 lower=[]
 for part in (lo,hi):
  assert all(part[i][0]<=part[i+1][0]for i in range(len(part)-1))
  for d,t,k,p in part:
   if part==lo:assert 0<=p<m and w[p]<d
   if t<100:assert rw[t]==d and k==0
   elif t<200:
    i,j=divmod(t-100,6)
    assert i>j and d==weight(k)+ws[i]+ws[j] and k in cols
   else:
    assert part==lo and k<len(lower) and d==lower[k][0]+ws[t-200]
    k=lower[k]
   if part==lo:lower.append((d,t,k))
 assert len(set(lower))==n
 return lower,hi,cols,w
def images(p1,p2):
 # The sample names here encode the field value, not the selected path.
 src=(('ev1.bin',p1),('ev3.bin',p1),('ev5.bin',p2),('ev19.bin',p2))
 ring=[];m=len(p1[2])
 for name,pl in src:
  x=array('H');x.frombytes((root/name).read_bytes())
  assert len(x)==m*(len(pl[0])+7)
  if name!='ev19.bin':assert max(x)<13
  ring.append(x)
 k={z:i for i,z in enumerate(p2[0])}
 wc=p1[3]
 c=[0]*5
 # Use b=1,3,5 to predict b=6+sqrt(2) for degrees <=2.
 # For degree 3, after subtracting this quadratic interpolant the residue
 # must be a base-field multiple of (b-1)(b-3)(b-5).
 def prod(x,y):
  a,b=x;c,d=y;return (a*c+2*b*d)%13,(a*d+b*c)%13
 pairs=[prod((3,1),(1,1)),prod((5,1),(1,1)),prod((5,1),(3,1))]
 pairs=[prod(x,(pow(y,-1,13),0))for x,y in zip(pairs,[8,-4,8])]
 u,v=prod(prod((5,1),(3,1)),(1,1))
 assert u or v
 for i,r in enumerate(p1[0]+[(104+h,None,j)for j,h in enumerate((0,*ws))]):
  z=k[r] if r[1]!=None else len(p2[0])+r[2]
  d=r[0]
  for j in range(bisect_left(wc,d-7),m):
   f,g,h,l=ring[0][i*m+j],ring[1][i*m+j],ring[2][z*m+j],ring[3][z*m+j]
   a=d-wc[j]
   if a<0:
    assert not(f or g or h or l);c[4]+=1;continue
   a//=2;c[a]+=1
   assert (l&255)<13 and (l>>8)<13
   if a<1:assert f==g==h
   if a<2:assert (f+h-2*g)%13==0
   A,B=[sum(r0*p[t]for r0,p in zip((f,g,h),pairs))%13 for t in range(2)]
   A-=(l&255);B-=(l>>8)
   if a<3:assert A%13==B%13==0
   else:assert (A*v-B*u)%13==0
 print('boundary matches through degree 3 and positions above weight',c)
def main():
 rw=check_inputs()
 plans=[plan(name,rw)for name in ('rplan.txt','plan2.txt','plan3.txt')]
 assert plans[0][1:]==plans[1][1:]==plans[2][1:]
 a,b,c=[set(p[0])for p in plans]
 print('identical top paths and saved labels',len(plans[0][1]),len(plans[0][2]))
 print('low counts',len(a),len(b),len(c),'union',len(a|b|c),'plan1-2',len(a-b),'plan3-2',len(c-b))
 if all((root/f'ev{k}.bin').exists()for k in (1,3,5,19)):
  images(*plans[:2])
if __name__=='__main__':main()
