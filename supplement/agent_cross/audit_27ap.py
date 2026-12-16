"""AP27: binomial Laurent expansion over Q with exact cancellations,
then F_13[H,c] terms through weight 13 using independently translated Hermite data.
"""
from audit_27local import *
from functools import lru_cache
if not __debug__:raise RuntimeError('assertions required')
D=fmpq_mat([[3,-4,0,-3],[5,-6,-8,-5],[-15,16,-16,0],[44,-52,48,-29]])
for i,v in enumerate([8,16,128,512]):
 for j in range(4):D[i,j]/=v
M=D.inv()
assert red(D.det()) and M.tolist()[2]==[fmpq(-3,8),-1,2,8]
def ring(names,n,finite):
 global N,T,Z,O,F,bino
 F=finite;N=n
 T=nmod_mpoly_ctx.get(names,13) if F else fmpq_mpoly_ctx.get(names)
 Z=T.gens()[0]*0;O=Z+1
 bino.cache_clear()
 return T.gens()
def scalar(q):return red(fmpq(q)) if F else q
@lru_cache(None)
def bino(m,k,i):
 if i==0:return 1
 return scalar(fmpq(1-m*(k+i-1),m*i))*bino(m,k,i-1)
# Dictionaries indexed by (t-degree, descending power of 1/y).
def add(f,key,v):
 if v:f[key]=f.get(key,Z)+v
def mulv(f,g):
 out={}
 for (a,j),u in f.items():
  if u:
   for (b,k),v in g.items():
    if a+b<=N and j+k<=25 and v:add(out,(a+b,j+k),u*v)
 return out
def fullrows(dq):
 A={};B={};p={(0,0):O}
 for k in range(N//2+1):
  for m,d,R in [(2,16,A),(4,8,B)]:
   for (a,j),v in p.items():
    for i in range((d-j)//4+1):
     add(R,(a,j+4*i),v*bino(m,0,k)*bino(m,k,i))
  p=mulv(p,dq)
 G=mulv(A,A);J=mulv(B,B)
 for m,v in dq.items():add(G,m,-v)
 for m,v in A.items():add(J,m,-v)
 L={}
 for j in range(20,25):
  for i in range(N+1):
   q=G.get((i,j),Z)
   if q:
    L[i,j-20]=q
    for (h,b),u in B.items():
     if i+h<=N and b+j<=25:add(G,(i+h,b+j),-u*q)
 R=[]
 for i in range(N+1):
  odd=[J.get((i,9),Z),G.get((i,17),Z),L.get((i,1),Z),G.get((i,25),Z)]
  R.append([G.get((i,18),Z),G.get((i,19),Z)]+[sum((scalar(v)*w for v,w in zip(row,odd)),Z)for row in M.tolist()])
 return R
def implicit(c,U):
 g={(2,6):c}
 def build():
  p=dict(g)
  for k,v in U(g).items():
   if k[1]!=9 and k[0]<=N:add(p,k,v)
  return fullrows(p)
 for i in range(2,N+1):
  q=i%4
  if q:
   r=build()[i]
   if q==1:
    g[i,5]=-r[2];g[i,9]=-r[3]
   else:g[i,q]=r[q-2]*128/35
 r=build()
 for i,row in enumerate(r):
  assert not any(row[:4]),i
  if i<13:assert not row[4],(i,row[4])
  if i<9:assert not row[5]
 assert g[2,2]==8*c/7 and g[3,3]==8*U(g).get((3,7),Z)/7
 assert g[5,5]==c*g[3,3] and g[5,9]==3*c*g[3,3]/4
 return g,r
def rational():
 c,*v=ring(tuple('cpqrstuv'),9,False)
 u={(i-4,i):v[i-7]for i in range(7,14)}
 g,r=implicit(c,lambda g:u)
 print('Q: T3 vanishes through weight 9 with arbitrary tails')
def finite(a,translated,z):
 h,c=ring(('h','c'),13,True)
 def tail(j,i):
  p=translated[j,i]
  return sum((red(p[t])*h**t*z**(j-i-t)for t in range(j-i+1)),Z)
 rji={(j,i):tail(j,i)for j in range(7,18)for i in range(7)}
 def shift(g):
  full=dict(g);full[0,0]=O;full[0,4]=O
  y={}
  for (t,i),v in full.items():
   if i>6:continue
   for j in range(7,18):
    if j-i+t<=13:add(y,(j-i+t,j),rji[j,i]*v)
  return y
 g,r=implicit(c,shift)
 u,v,w=shift(g).get((5,9),Z)-g[5,9],r[9][5],r[13][4]
 if not z:
  assert (u,v,w)==(Z,Z,11*h**13)
 else:
  d=u.resultant(v,1).gcd(w.resultant(v,1)).gcd(w.resultant(u,1))
  s={10:7,11:3,12:-1}[a]
  assert d==(h-s)**(5 if a==12 else 1)
  assert (w if a==12 else u).subs({'h':s})=={10:12,11:11,12:1}[a]
  print('AP original high equations',a,d)
if __name__=='__main__':
 rational()
 for a in (10,11,12):
  r=shifted(a)
  for z in (1,0):finite(a,r,z)


