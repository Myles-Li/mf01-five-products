"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from matrix170 import *
from agent_five.module170 import K2,sig
A23,A24,Q25,_,_=extra()
eq.extend([(23,A23),(24,A24)])
# Use M=1 for all weighted layers; tags do not influence pivot selection.
def buildtag(limit=12,stop=34):
 ms=terms(limit)
 rules={};bvec=[];hist=[];rem=[]
 eq1=[(r,wmax(p),cut(p))for r,p in eq]
 for n in range(stop+1):
  cols=sorted([(u,i,(n-4*i-6*j-3*u)//5,j) for i,j in ms for u in range((n-4*i-6*j)//3+1)if (n-4*i-6*j-3*u)%5==0],key=rankkey,reverse=True)
  this={}
  for idx,(r,w,p) in enumerate(eq1):
   for i,j in terms(limit-w):
    t=n-r-4*i-6*j
    for u in range(t//3+1):
     if (t-3*u)%5:continue
     factor=(u,i,(t-3*u)//5,j)
     mid={plus(factor,m):x for m,x in p.items()}
     mid[-idx-1]=c**u*d**i*e**factor[2]*g**j
     row=reduce_dict(mid,rules)
     for m in cols:
      x=row.pop(m,nil)
      if not x:continue
      assert x.is_constant()
      if m in this:
       subtract(row,this[m],x)
      else:
       this[m]={m0:v/x for m0,v in row.items()if v}
       break
     else:
      p0=clean(row)
      if p0:rem.append((n,p0))
  for m in reversed(cols):
   if m in this:rules[m]=reduce_dict(this[m],rules)
  spare=[m for m in cols if m not in rules]
  bvec.extend(spare);hist.append(len(spare))

 return rules
# The ordinary rows carry e as the independent slot for M; A23,A24
# must also be homogenized before constructing the combination.
from agent_five.base170 import recast
eq[-2:]=[(23,recast(A23,23)),(24,recast(A24,24))]
rules=buildtag(13,26)
out=reduce_dict({**cut(c*eq[10][1]),-11:c},rules)
fac=[out.get(-i-1,nil)for i in range(12)]
lhs=sum(p*v for (_,p),v in zip(eq,fac))
assert lhs.compose(z,a,b,c,d,one,g)==z*Q25
print('tag counts',list(map(len,fac)))
# Flatten B, theta, p17, p19 into raw X rows.
p9,p17,p18,p19,p20,p21,pps,p25,Bb,th=[p for _,p in eq[:10]]
s0=fac[8]
fac[5]+=s0
fac[2]-=s0*take(p21,0,3)/8
fac[1]-=s0*d/3
fac[0]-=s0*5*d**3
t0=g*p19+sig*d*p18/2+10*d*d*p17-d**4*p9
s0=fac[9]
fac[3]+=s0*g
fac[2]+=s0*sig*d/2
fac[1]+=s0*10*d*d
fac[0]-=s0*d**4
fac[4]-=s0*take(t0,2,2)/9
fac[2]+=fac[3]*(z+3*a)/8
fac[0]-=fac[1]*K2*g
fac=fac[:8]+fac[10:]
raw=[sub(F[9]),sub(F[17]),sub(F[18]),sub(F[19]),sub(L[0]),sub(F[21]),sub(psi),sub(F[25]),A23,A24]
assert sum(x*y.compose(z,a,b,c,d,one,g)for x,y in zip(raw,fac))==z*Q25
with (here/'A25.cert').open('w',encoding='ascii')as f:
 for i,x in enumerate(fac):
  for m,v in x.to_dict().items():print(i,*m,int(v),file=f)
print('verified counts',list(map(len,fac)))

