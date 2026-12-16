from odd169 import *
from functools import lru_cache
def initial():
 b,c,d,e,f=nmod_mpoly_ctx.get(('b','c','d','e','f'),13).gens()
 F,L,J,E,Q=forms([1+b*0,b*0,b,c,d,e,f]+[b*0]*25)
 return {**F,20:L[0],22:L[2],23:L[3],10:J[0],11:J[1],13:J[2]-c*J[0]}
def axis(leading='c'):
 b,r,d,s,f=nmod_mpoly_ctx.get(('b','r','d','s','f'),13).gens()
 def ev(h,k):
  out=0*b
  for (i,j,l,m,n),x in h.to_dict().items():
   if leading=='e':j,m=m,j
   assert j+m>=k%2 and (j+m)%2==k%2
   out+=int(x)*b**i*r**((j+m)//2)*d**l*s**m*f**n
  return out
 D={k:ev(h,k)for k,h in initial().items()}
 C=1+0*b if leading=='c' else s
 return (b,r,d,s,f),{**D,'small':2*D[23]-C*D[20]/4,'edge':2*D[23]-27*C*D[20]/16,'high':D[21]-7*C*D[18]/12}

def monomial(x,e):
 y=x*0+1
 for z,m in zip(x.context().gens(),e):
  if m:y*=z**m
 return y
def key(t):return (sum(t),tuple(-j for j in t[::-1]))
def lead(f):return max(f.to_dict(),key=key)
def divides(x,y):return all(i<=j for i,j in zip(x,y))
def delta(x,y):return tuple(i-j for i,j in zip(x,y))
def lcm(x,y):return tuple(max(i,j)for i,j in zip(x,y))
def normalize(f):
 if not f:return f
 return f/int(f.to_dict()[lead(f)])
def reducepoly(f,G):
 a=f*0
 while f:
  t=lead(f);v=int(f.to_dict()[t])
  for d,h in G:
   if divides(d,t):
    f-=v*monomial(f,delta(t,d))*h;break
  else:
   y=v*monomial(f,t);a+=y;f-=y
 return a
def gb(F):
 import heapq
 G=[];pairs=[]
 def add(f):
  f=normalize(reducepoly(f,G))
  if not f:return
  d=lead(f)
  for i,(t,h) in enumerate(G):
   v=lcm(t,d)
   if sum(v)<sum(t)+sum(d):heapq.heappush(pairs,(key(v),i,len(G),v))
  G.append((d,f))
 for f in F:add(f)
 done=set()
 while pairs:
  _,i,j,u=heapq.heappop(pairs)
  if G[-1][1]==1:return [G[-1]]
  done.add((i,j))
  if any(divides(t,u) and tuple(sorted((i,k))) in done and tuple(sorted((j,k)))in done for k,(t,h) in enumerate(G)):continue
  t,h=G[i];r,g=G[j]
  add(monomial(h,delta(u,t))*h-monomial(h,delta(u,r))*g)
 out=[]
 for i,(d,f) in enumerate(G):
  if any(divides(t,d)for j,(t,h) in enumerate(G)if i!=j):continue
  q=reducepoly(f,[a for j,a in enumerate(G)if j!=i]);out.append((d,normalize(q)))
 return out

def solutions(idx,chart='c',b0=1):
 (b,r,d,s,f),D=axis(chart)
 if chart=='c':
  v=r-D[9]/20
  assert not v.derivative(1)
  def sub(q):return q.compose(b,v,d,s,f).subs({'b':b0})
 else:
  def sub(q):return q.subs({'b':b0,'s':0})
 G=gb([sub(D[k])for k in idx])
 print(chart,idx,b0,'size',len(G),[str(x.factor())for t,x in G][:8])
if __name__=='__main__':
 for chart in ['c','e']:
  for idx in [[9,17,18,21,11,13],[9,17,18,21,'small'],[9,17,18,21,'edge'],[9,17,'high',11,13]]:
   solutions(idx,chart)
