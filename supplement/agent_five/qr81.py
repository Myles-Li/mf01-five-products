"""170-point quadratic quotient over any algebraically closed extension of F13.
Run from MF-01 with tmp/deps on PYTHONPATH, preserving assertions.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
if not __debug__: raise RuntimeError("assertions required")
from agent_five.base170 import *
eq=rows()
def weight(m):
 k,i,l,j=m
 return 3*k+4*i+5*l+6*j
def rankkey(m):return (weight(m),m[3],m[1],m[2],m[0])
def cut(p):
 out={}
 for m,x in p.to_dict().items():
  out.setdefault(m[3:],{})[m[:3]+(0,0,0,0)]=x
 return {m:T.from_dict(s) for m,s in out.items()}
def plus(s,m):return tuple(i+j for i,j in zip(s,m))
def subtract(row,rhs,fac):
 for t,x in rhs.items():row[t]=row.get(t,nil)-x*fac
def clean(row):return {m:x for m,x in row.items()if x}
def reduce_dict(row,rules):
 for m in sorted((m for m in row if m in rules),key=rankkey,reverse=True):
  v=row.pop(m)
  if v:subtract(row,rules[m],v)
 return clean(row)
def build(limit=12,stop=34):
 ms=terms(limit)
 rules={};bvec=[];hist=[];rem=[]
 eq1=[(r,wmax(p),cut(p))for r,p in eq]
 for n in range(stop+1):
  cols=sorted([(u,i,(n-4*i-6*j-3*u)//5,j) for i,j in ms for u in range((n-4*i-6*j)//3+1)if (n-4*i-6*j-3*u)%5==0],key=rankkey,reverse=True)
  this={}
  for pi,(r,w,p) in enumerate(eq1):
   for i,j in terms(limit-w):
    t=n-r-4*i-6*j
    for u in range(t//3+1):
     if (t-3*u)%5:continue
     factor=(u,i,(t-3*u)//5,j)
     row=reduce_dict({plus(factor,m):x for m,x in p.items()},rules)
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
 assert all(m in bvec for v in rules.values()for m in v)
 assert all(m in bvec for n,v in rem for m in v)
 return bvec,rules,rem,hist
def transit(bvec,rules,s):
 return [{p:-v for p,v in rules[t].items()}if (t:=plus(s,m))in rules else {t:one}for m in bvec]

def join(v):return sum((p*c**k*d**i*e**l*g**j for (k,i,l,j),p in v.items()),nil)
def minz(v):return min((m[0]for p in v.values()for m in p.monoms()),default=0)

# Produce short rows by exact normal form, then divide only by a common power of z.
def lift(total,limit,source,power,top):
 bv,rr,rs,hs=build(limit,total)
 raw=reduce_dict(cut(source),rr)
 assert (total,raw) in rs and minz(raw)==power
 rem=join(raw)
 q,s=divmod(rem,z**power)
 assert not s and rem==z**power*q
 assert q.compose(nil,nil,nil,c,d,e,g)==top
 eq.append((total-power,q))
 return q

q23=lift(25,12,eq[7][1],2,12*c**6*e+8*c**5*d**2+3*c*e**4)
q24=lift(26,13,e*eq[5][1],2,11*c**8+10*c**3*e**3+5*d*e**4)
q25=lift(26,13,c*q23,1,c**5*e**2+e**5)
assert [(len(x),wmax(x))for x in [q23,q24,q25]]==[(2066,10),(2389,11),(2785,11)]

def profile(limit=13,stop=32):
 # Independent homogeneous slices at z=a=b=0. Uses only ordinary ranks.
 ms=terms(limit)
 wc=[4*i+6*j for i,j in ms]
 inputs=[]
 for n,p in eq:
  H=p.compose(nil,nil,nil,c,d,e,g)
  for i,j in terms(limit-wmax(p)):
   F=H*d**i*g**j
   inputs.append((n+4*i+6*j,[(m[3],m[5],ms.index((m[4],m[6])),int(t))for m,t in F.to_dict().items()]))
 hist=[]
 for n in range(stop+1):
  ids=[(k,(n-w-3*k)//5,j) for j,w in enumerate(wc)for k in range((n-w)//3+1)if not (n-w-3*k)%5]
  ids={j:i for i,j in enumerate(ids)}
  lines=[(k,(n-r-3*k)//5,row)for r,row in inputs for k in range((n-r)//3+1)if not (n-r-3*k)%5]
  A=nmod_mat(len(lines),len(ids),13)
  for i,(k,l,row)in enumerate(lines):
   for c0,e0,j,t in row:A[i,ids[k+c0,l+e0,j]]=t
  hist.append(len(ids)-A.rank())
 return hist

bv,rr,rs,hs=build(13,32)
assert len(bv)==81 and len(rs)==41 and hs==profile()
assert hs==[1,0,0,1,1,1,2,1,2,2,3,3,4,3,4,5,6,4,6,5,6,4,6,3,3,1,4,0,0,0,0,0,0]
CT=transit(bv,rr,(1,0,0,0))
MT=transit(bv,rr,(0,0,1,0))
def verifyrow(n,row):
 for m,x in row.items():
  assert m in bv
  for t in x.monoms():assert not any(t[3:]) and n-weight(m)==t[0]+t[1]+2*t[2]
for n,row in rs:verifyrow(n,row)
for step,table in [(3,CT),(5,MT)]:
 for m,row in zip(bv,table):verifyrow(weight(m)+step,row)
# Exact division by z is optional but lowers subsequent row degrees.
R=[(n-k,{m:p//z**k for m,p in v.items()})for n,v in rs for k in [minz(v)]]
def number(q,v):
 return nmod_mat([[int(row.get(m,nil)(*v,0,0,0,0))for m in bv]for row in q],13)
words=['','C','M','CC','CM','MC','MM']
def witness(pt):
 C0=number(CT,pt);M0=number(MT,pt)
 Z=number([row for n,row in R],pt)
 tab=[];profile=[]
 for w in words:
  f=Z
  for tag in w:f=f*(C0 if tag=='C' else M0)
  for i,v in enumerate(f.tolist()):tab.append((R[i][0]+w.count('C')*3+w.count('M')*5,w,i,v))
  if w in ('','M','MM'):profile.append(nmod_mat([v for _,_,_,v in tab],13).rank())
 # Keep a deterministic low-weight nonzero minor. Its polynomial must vanish at every true base.
 selected=[];mat=[]
 for n,w,i,row in sorted(tab):
  if nmod_mat(mat+[row],13).rank()>len(mat):
   mat.append(row);selected.append((n,w,i))
  if len(mat)==len(bv):break
 assert len(mat)==81
 return profile,selected,sum(n for n,_,_ in selected)-sum(map(weight,bv)),int(nmod_mat(mat,13).det())

if __name__=='__main__':
 print('Profiles',hs,'rows',len(rs))
 print('Terms',[sum(len(p)for v in q for p in v.values())for q in (CT,MT,[r for w,r in R])])
 m=1
 for p in [(1,2,3),(1,4,5)]:
  h,sel,deg,val=witness(p)
  print('Specialization',p,h,'max weight',max(n for n,w,i in sel),'minor weight',deg,'value',val)
  src=here/('qr81_minor'+str(m)+'.txt')
  out=''.join(str(n)+' '+(w or '-')+' '+str(i)+'\n'for n,w,i in sel)
  if src.exists():assert src.read_text(encoding='ascii')==out
  else:src.write_text(out,encoding='ascii')
  m+=1

